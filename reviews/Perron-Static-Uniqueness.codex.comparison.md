# Fidelity comparison: Perron-Static-Uniqueness

Auditor: codex (OpenAI), 7 December 2026. Scope: the two requested uniqueness
theorems and their challenge. No other system's comparison or seeded-test
expectations were read. The source reconstruction below was written before
opening the target note, production Lean, or challenge.

## Source premises and quantifiers, recorded first

The canonical citation is `tranHamiltonJacobiEquationsTheory2021`, Hung Vinh
Tran, *Hamilton–Jacobi Equations: Theory and Applications*. I read the author's
`literature/books/Tran2021/chapter1-HJ.tex` in the main checkout at
``; this worktree does not
contain `literature/`. Its SHA-256 is
`f499d1731e07b5688a8122c1a5d06cf943fba5fa8f8e4ca8b122627e828c84fb`, matching
`paper_registry/inventory/Tran2021-sources.sha256`.

1. The setting is all of finite-dimensional Euclidean space, with a real-valued
   unknown and a real Hamiltonian `H(x,p)`. The equation is
   `u(x) + H(x,Du(x)) = 0` everywhere in `R^n` (lines 1450–1453).
   There is no boundary condition, time variable, probability measure, or
   normalization of the solution.
2. Assumption `con:H-coercive` (lines 1505–1511) requires, for **every** `R > 0`,
   boundedness and uniform continuity of `H` on `R^n × B(0,R)`. The bound and
   continuity modulus may depend on `H` and `R`, but are uniform in `x` and in
   the momenta in that strip. Uniform coercivity means that for every real
   level `M`, there exists a radius beyond which `H(x,p) > M` for **all** `x`
   and **all** sufficiently large `p`. It is not pointwise coercivity in `x`.
   Convexity, differentiability, and a global Lipschitz bound on `H` are absent.
3. Define `C0 = sup_x |H(x,0)|` (line 1512). It is finite and nonnegative.
   Choose **any** `C1 > 0` for which, for every `x,p`,
   `H(x,p) ≤ C0 + 1` implies `|p| ≤ C1` (lines 1514–1517).
   Coercivity guarantees such a choice; `C1` need not be optimal.
4. Theorem 1.30 (lines 1519–1527) defines, at every `x`, the supremum of
   `v(x)` over viscosity subsolutions `v` with the **global** pointwise bounds
   `-C0 ≤ v ≤ C0` and global Lipschitz constant at most `C1`. The source writes
   the latter as `||Dv||_L∞ ≤ C1` and explicitly calls this its Lipschitz
   constraint (lines 1531–1532, 1585). The competitor `v ≡ -C0` makes this
   family nonempty. Its pointwise supremum is a bounded Lipschitz viscosity
   solution; existence and the solution property are conclusions, not premises.
5. Theorem 1.31 (lines 1591–1595) assumes exactly `con:H-coercive`, refers to
   that Perron function, and states that it is the **unique Lipschitz viscosity
   solution**. Thus every globally Lipschitz viscosity solution equals it
   pointwise. The printed theorem does not explicitly assume that this competing
   solution is bounded, nor fix its Lipschitz constant to `C1`.
6. Remark 1.21(3) (lines 999–1015) explains comparison with a Lipschitz solution
   using only stripwise bounded uniform continuity of `H`; its other solution
   is in `BUC(R^n)`. The discussion at lines 1582–1587 points to this remark.
   Lemma 1.32 (lines 1602–1629) proves that every `BUC` solution under the same
   Hamiltonian assumptions is Lipschitz. The bound by `C0` is stated again in
   Exercise `exe:u-bounded` (lines 1647–1654). A theorem about merely bounded
   continuous solutions therefore requires an explicit justification that
   uniform continuity follows; it is not a verbatim quotation of Lemma 1.32.
7. The static viscosity convention is continuous `u`, tested at every point
   against every upper/lower first-order supporting gradient (lines 468–485).
   Equivalently, a `C^1` test touching locally from above/below gives
   `u(x) + H(x,Dφ(x)) ≤ 0` / `≥ 0`. Both inequalities are required for a
   solution. There is no differentiability assumption on `u`. The relevant
   derivative is the test function's derivative, not a fallback derivative of
   `u`.

The conclusion has no new numerical constant or existential choice: it
identifies each eligible solution with the specified Perron function for the
same `H`. In particular it must not assume the desired equality, comparison
principle, or a universal theorem hidden in a bundle.

## Verdict and source-to-note comparison

Verdict: PASS

Both statements are faithful and mathematically sound. Part 1 includes every
globally Lipschitz viscosity solution, without an extra boundedness hypothesis.
Part 2 explicitly advertises its larger class of bounded continuous solutions,
and the source's gradient/cone argument proves this strengthening. No hypothesis
is excess. The solution property and uniqueness are conclusions, not bundled
assumptions. The following checks apply to both named declarations.

The note's Statement matches Theorem 1.31 together with the construction in
Theorem 1.30. Its Fidelity section identifies the added boundedness argument
for a Lipschitz competitor and the strengthening in Part 2. More precisely,
Lemma 1.32 itself prints `BUC`, not just bounded continuity; the stronger version
follows from its proof, as verified below. This distinction does not invalidate
the note, which expressly calls Part 2 stronger and explains its reduction.
The canonical bibliography entry and the cited theorem/line numbers agree with
the local source. Empty `sources: []` in front matter does not erase the explicit,
correct citation in Fidelity.

The existential packaging of `C1` does not restrict the uniqueness class. It
constructs one admissible envelope independently of every later competitor.
Theorem 1.30 also works for every admissible cutoff, and comparison identifies
all such envelopes, so the source's unspecified choice of cutoff is respected.
Allowing `C1 = 0` instead of demanding positivity is harmless: a positive
admissible cutoff is obtained by increasing it by one, and uniqueness identifies
the new envelope with the old one. This is not loss of a mathematical endpoint.

The 7 December 2026 entry in `docs/SPEC_CHANGES.md`, headed
`perronStatic_unique_lipschitz without boundedness`, records the removal of the
old boundedness hypothesis. I checked the current statement, not that older
version. The source already justifies the current unrestricted Lipschitz class.

## Binder and hypothesis tables

Write `E = EuclideanSpace ℝ (Fin n)`, `C0 = sup_y |H(y,0)|`, and
`U = perronStaticSupremum H C0 C1`. Conclusion binders and predicates are included
as well as input hypotheses. Repeated definitional binders are expanded in the
shared tables after the two target tables.

### `perronStatic_unique_lipschitz`

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `n : ℕ` | source | Dimension of the Euclidean whole space; the zero-dimensional case is checked below. |
| `H : E → E → ℝ` | source | The real Hamiltonian; currying changes no quantifier. |
| `hH : IsCoerciveStaticHamiltonian H` | source | Exactly assumption `con:H-coercive`; all three fields are expanded below. |
| `∃ C1 : ℝ≥0` | source | The coercivity cutoff chosen before the envelope and before any competitor. Positivity can be recovered by enlargement. |
| Sublevel clause: `∀ x : E` | source | Uniformly over all space points, line 1516. |
| Sublevel clause: `∀ p : E` | source | Uniformly over all momenta, line 1516. |
| Sublevel premise `H x p ≤ C0 + 1` | source | Precisely the displayed sublevel condition. |
| Sublevel conclusion `‖p‖ ≤ C1` | source | Precisely the cutoff bound. |
| `LipschitzWith C1 U` | source | Global Lipschitz conclusion of Theorem 1.30. |
| `IsStaticViscositySolution univ (fun x r p => r + H x p) U` | source | Existence as a solution of the actual equation, not a premise. |
| `∀ L : ℝ≥0` | source | Every finite global Lipschitz constant, with no constraint relative to `C1`. |
| `∀ w : E → ℝ` | source | Every competing real-valued solution. |
| `LipschitzWith L w` | source | Exactly the Lipschitz uniqueness class in Theorem 1.31. |
| `IsStaticViscositySolution univ (fun x r p => r + H x p) w` | source | The competitor solves the same equation everywhere. |
| `w = U` | source | Pointwise equality of functions, not equality almost everywhere or up to constants. |

### `perronStatic_unique_bounded_continuous`

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `n : ℕ` | source | The same Euclidean setting. |
| `H : E → E → ℝ` | source | The same Hamiltonian. |
| `hH : IsCoerciveStaticHamiltonian H` | source | The same three source assumptions; no additional comparison assumption. |
| `∃ C1 : ℝ≥0` | source | A cutoff for the same Perron construction, chosen independently of `w`. |
| `LipschitzWith C1 U` | source | Theorem 1.30's global Lipschitz conclusion. |
| `IsStaticViscositySolution univ (fun x r p => r + H x p) U` | source | Theorem 1.30's solution conclusion. |
| `∀ w : E → ℝ` | source | The competing solution discussed after Theorem 1.31. |
| `Bornology.IsBounded (Set.range w)` | source | Boundedness in Lemma 1.32; on real values this is a global absolute bound. |
| `Continuous w` | source | Continuity required by Definition 1.9 and implied by the source's `BUC`; the omitted uniform continuity is derived below. |
| `IsStaticViscositySolution univ (fun x r p => r + H x p) w` | source | Same viscosity equation as Lemma 1.32. |
| `w = U` | source | Uniqueness obtained from Theorem 1.31 after proving the competitor Lipschitz. |

The second table's `source` classification for continuity means that this
assumption is present in the source, not that `Continuous` equals `BUC`.
Dropping uniform continuity enlarges the quantified class rather than imposing
an excess assumption; the proof of the enlarged claim is given below.

### Every field of `IsCoerciveStaticHamiltonian`, in both statements

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| Structure parameter `{n : ℕ}` | source | Euclidean dimension. |
| Structure parameter `H : E → E → ℝ` | source | The Hamiltonian to which the assumptions apply. |
| `bdd_ball` | source | Bounded image of `H` on each full spatial strip, the bounded part of `BUC`. |
| `bdd_ball`: `∀ R : ℝ` | source | Every strip radius. |
| `bdd_ball`: `R > 0` | source | Positive-radius restriction exactly as printed. |
| `uc_ball` | source | Joint uniform continuity on each strip, the uniformly continuous part of `BUC`. |
| `uc_ball`: `∀ R : ℝ` | source | Every strip radius, independently of the preceding field. |
| `uc_ball`: `R > 0` | source | The same source restriction. |
| `coercive` | source | Tendency of `inf_x H(x,p)` to `+∞` as momentum leaves every bounded set. |
| `coercive`: `p : E` in the function whose limit is taken | source | All momenta tending to infinity, not one selected direction. |
| `coercive`: `x : E` in `⨅ x, H x p` | source | Infimum over all spatial points; this enforces uniformity in space. |
| Strip image's `(x,p) ∈ univ ×ˢ ball 0 R` | source | Exactly `R^n × B(0,R)`; the spatial variable is never restricted to a compact set. |

The bundle has only these three fields. In ordinary quantifiers, `bdd_ball`
gives a bound depending on `H,R` but not `x,p`; `uc_ball` gives for each positive
tolerance a positive distance depending on `H,R,tolerance` but not the two
points in the strip; and `coercive` gives for each level a single radius valid
for every `x,p`. None of these fields is the theorem being audited.

### Shared definitions, inner binders, and typing

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `y : E` in every occurrence of `C0 = ⨆ y, abs (H y 0)` | source | The supremum over all spatial points at zero momentum. |
| `perronStaticSubsolutions`: `{n : ℕ}` | source | Same spatial dimension. |
| `perronStaticSubsolutions`: `H` | source | Same Hamiltonian. |
| `perronStaticSubsolutions`: `C0 : ℝ` | source | The barrier constant, specialized here to its prescribed supremum. |
| `perronStaticSubsolutions`: `C1 : ℝ≥0` | source | The global Lipschitz cutoff. |
| Family member `v : E → ℝ` | source | Every admissible function in the source supremum. |
| Family bound: `∀ x : E` | source | Pointwise bounds on the entire space. |
| Family bound: `-C0 ≤ v x` | source | Lower barrier. |
| Family bound: `v x ≤ C0` | source | Upper barrier. |
| Family condition `LipschitzWith C1 v` | source | The source's uniformly bounded Lipschitz constraint. |
| Family condition `IsStaticViscositySubsolution univ F v` | source | The source's subsolution constraint, with `F(x,r,p)=r+H(x,p)`. |
| `perronStaticSupremum`: `{n : ℕ}` | source | Same dimension. |
| `perronStaticSupremum`: `H` | source | Same Hamiltonian. |
| `perronStaticSupremum`: `C0 : ℝ` | source | The barrier parameter. |
| `perronStaticSupremum`: `C1 : ℝ≥0` | source | The Lipschitz parameter. |
| `perronStaticSupremum`: `x : E` | source | Every evaluation point. |
| Evaluation image: `v : E → ℝ`, restricted to the admissible family | source | The set of all admissible values `v(x)`. |
| Each static viscosity predicate: `{n : ℕ}` | source | Dimension in Definition 1.9. |
| Each static viscosity predicate: `Ω : Set E`, here fixed to `univ` | source | Whole-space equation; `univ` is open. |
| Each static viscosity predicate: `F : E → ℝ → E → ℝ` | source | Definition 1.9's equation, specialized to `r+H(x,p)`. |
| Each static viscosity predicate: `u : E → ℝ` | source | The function being tested. |
| `IsStaticViscositySolution`'s subsolution conjunct | source | Every upper jet must give `F ≤ 0`. |
| `IsStaticViscositySolution`'s supersolution conjunct | source | Every lower jet must give `F ≥ 0`. |
| Subsolution: `∀ x : E` | source | Every test point. |
| Subsolution: `x ∈ Ω` | source | Point lies in the equation's domain; automatic on `univ`. |
| Subsolution: `∀ p : E` | source | Every possible upper jet. |
| Subsolution: `p ∈ frechetSuperdiffWithin Ω u x` | source | Definition 1.7's upper first-order supporting gradient, on this open whole space. |
| Supersolution: `∀ x : E` | source | Every test point. |
| Supersolution: `x ∈ Ω` | source | Same domain condition. |
| Supersolution: `∀ p : E` | source | Every possible lower jet. |
| Supersolution: `p ∈ frechetSubdiffWithin Ω u x` | source | Definition 1.7's lower first-order supporting gradient. |
| Both `frechetSuperdiffWithin` and `frechetSubdiffWithin`: `E : Type*` | typing | Instantiated here to the fixed Euclidean space, not an abstract-space generalization of the targets. |
| Both relative differentials: `[NormedAddCommGroup E]` | typing | Canonical Euclidean norm and additive structure. |
| Both relative differentials: `[InnerProductSpace ℝ E]` | typing | Canonical Euclidean dot product. |
| Both relative differentials: `Ω : Set E` | source | The source domain, here `univ`. |
| Both relative differentials: `u : E → ℝ` | source | The function whose first-order support is tested. |
| Both relative differentials: `x : E` | source | The supporting point. |
| Both relative differentials: `p : E` | source | The candidate supporting gradient. |
| Both relative differentials: `∀ ε : ℝ` | source | Epsilon formulation of the source's limsup/liminf condition. |
| Both relative differentials: `0 < ε` | source | Every positive first-order tolerance. |
| Both relative differentials: `∀ᶠ y in 𝓝[Ω] x` | ruled (pending_decisions.md, R13) | Relative-neighborhood formulation; on `univ` it is exactly the ambient source condition. |
| Equation lambda: `x : E` | source | The spatial argument of `H`. |
| Equation lambda: `r : ℝ` | source | The scalar value of the unknown, with coefficient one. |
| Equation lambda: `p : E` | source | The gradient argument of `H`. |

There are no user-supplied typeclass instances or extra project structures in
either signature. `ℝ≥0` is Mathlib's nonnegative real subtype; its nonnegativity
proof encodes the stated sign of the constants. `LipschitzWith K f` quantifies
over every pair of points and bounds their image distance by `K` times their
distance, not a local or almost-everywhere condition.

## Note-to-Lean and challenge comparison

I read `lean/PDEBase/HamiltonJacobi/PerronStaticUnique.lean`, its challenge, both
`Spec/HamiltonJacobi/{StaticViscosity,PerronStatic}.lean` files, and the relevant
results in `PerronStatic.lean`, `StaticLipschitz.lean`, and
`StaticComparisonLipschitz.lean`. Both theorem signatures are identical in
production and challenge, including quantifier order and every conjunction.
The challenge imports Mathlib and the two Spec modules, with no solution import.
Its JSON configuration names both intended targets and the usual three permitted
axioms. The current exported challenge check reports PASS for both targets and
has an empty `unproved` list.

Part 1 says `∃ C1, ... ∧ ∀ L w, ...`, not `∀ w, ∃ C1, ...`: the solution does
not depend on the rival. It does not constrain `L` by `C1` or assume `w` belongs
to the Perron family. Part 2 uses the same existential order. It does not repeat
the cutoff's sublevel bound in its conclusion, just as the note states, and its
proof uses the witness from Part 1. Equality is extensional equality of the
real-valued functions. No domain, inequality sign, gradient variable, discount
coefficient, or endpoint differs between the note and Lean.

## Independent proof checks and dependence of constants

**Existence and the envelope.** Stripwise `BUC` implies continuity of `H` near
every finite momentum and a finite `C0`. Uniform coercivity supplies a cutoff
for `H ≤ C0+1`. The constant `-C0` belongs to the family. The supremum stays
between the two barriers and retains the common Lipschitz bound. Stability
under suprema makes it a subsolution. If a lower test violated the supersolution
inequality, the standard local raised-test-function/max construction would
produce an admissible subsolution larger at its touching point, contradicting
the supremum. These are precisely the hypotheses and conclusions of the
production result `perronStaticSupremum_isStaticViscositySolution` used here.

**Every Lipschitz solution is bounded.** Fix a competitor with Lipschitz constant
`L`. At almost every point it is differentiable, and the viscosity equation
there reads `w(x) = -H(x,Dw(x))`, with `|Dw(x)| ≤ L`. Choose a bound `M` for `H`
on the strip of radius `L+1`. Then `|w| ≤ M` at almost every point. Lebesgue
measure has full support on Euclidean space, and continuity extends this bound
everywhere. The production private lemma implements this argument, using
`gradient`/`fderiv` only at differentiability points. Alternatively, one can
bound `w` on the dense upper/lower jet contact sets of the source, since every
jet of an `L`-Lipschitz function has norm at most `L`.

**Comparison is derived, not assumed.** Compare the bounded Perron solution
and this bounded competitor by doubling the spatial variables with a quadratic
distance penalty and a small quadratic localization. At a maximizing pair,
Lipschitz continuity on one side bounds the doubled test gradients in a fixed
momentum ball; localization contributes a gradient tending to zero. The two
viscosity inequalities bound the positive difference of the functions by a
difference of `H` at nearby arguments in that ball. Stripwise joint uniform
continuity makes this difference tend to zero. Reversing subsolution and
supersolution roles gives the opposite inequality. This verifies the use of
Remark 1.21(3) and `staticViscosity_unique_of_lipschitz`, rather than presuming
a global Lipschitz condition on `H`.

**Bounded continuity suffices.** Let `|w| ≤ M` and let `w` be continuous and a
viscosity subsolution. Every supergradient satisfies `H(x,p) ≤ -w(x) ≤ M`.
Uniform coercivity gives a finite `K` with `|p| ≤ K` for all these gradients.
For any `y` and any `ε>0`, the continuous function
`w(x) - (K+ε)|x-y|` attains a maximum, by boundedness and decay at infinity.
If its maximum were at `x ≠ y`, the cone, smooth near that point, would give a
supergradient of norm `K+ε`, a contradiction. Hence
`w(x)-w(y) ≤ (K+ε)|x-y|` for every `x`. Interchange the points and let `ε` tend
to zero. Thus `w` is globally Lipschitz and uniformly continuous. Part 1 now
applies. This proves the strengthening independently of any unspoken `BUC`
convention and agrees with the invoked `staticViscosity_lipschitz_of_coercive`.

`C0` depends only on `H` (and its spatial dimension). The existential `C1` may
depend only on the same data, not on `L` or `w`, which are quantified later.
Intermediate bounds `M` and `K` may depend on the competitor or its Lipschitz
constant; they do not appear in the final envelope or equality. Different
valid cutoffs give the same envelope by the comparison just proved. There is
no hidden dependence on a chosen test, point, sequence, or representative.

## Definitions: separate checks

| Definition used | Body | Carrier or type | Independence of representatives | Characterizes the source | Arbitrary choice or fallback |
|---|---|---|---|---|---|
| `IsCoerciveStaticHamiltonian` | PASS: exactly three stated conditions | PASS: real Hamiltonian on Euclidean position and momentum | PASS: pointwise function, no quotient | PASS: strip `BUC` and uniform coercivity, not mere pointwise coercivity | PASS under its fields: each infimum is of a nonempty bounded-below range |
| `frechetSuperdiffWithin` / `frechetSubdiffWithin` | PASS: correct upper/lower epsilon inequalities and signs | PASS in use: subsets of Euclidean momentum space | PASS: on `univ` there are no external-domain values or quotient choices | PASS: equivalent to source Definition 1.7; at `y=x` the extra test is tautological | PASS: no choice, derivative fallback, or division |
| Static subsolution / supersolution / solution predicates | PASS: correct inequalities; solution is their conjunction | PASS in use: global real functions with continuity supplied separately | PASS: actual functions, not almost-everywhere classes | PASS in these statements: equivalent to Definition 1.9 because continuity is available and the domain is open | PASS: no chosen jets and no `fderiv` of a potentially nondifferentiable solution in the definition |
| `perronStaticSubsolutions` | PASS: both barriers, uniform Lipschitz bound, and subsolution condition | PASS: set of real-valued functions on `E` | PASS: pointwise functions, no Sobolev representative ambiguity | PASS: the full source family, not a preselected subset or singleton | PASS: nonempty by the constant lower barrier |
| `perronStaticSupremum` | PASS: supremum of the full evaluation image | PASS: finite real number at each point under these hypotheses | PASS: no quotient or representative selection | PASS: least upper bound of exactly the source's admissible values | PASS in these targets: nonempty, bounded evaluation range excludes the totalized real `sSup` fallback |

The viscosity predicates alone deliberately omit continuity, as recorded in
`pending_decisions.md`, R13. Here every admissible `v` and the envelope are
Lipschitz; the first theorem's `w` is Lipschitz; the second theorem explicitly
assumes `Continuous w`. No discontinuous function enters a source solution
class through that convention. The epsilon definitions use ordinary neighborhoods
on `univ` and are the first-order small-error condition, not the stronger global
convex supporting-hyperplane condition.

## Vacuity, junk values, endpoints, and known traps

For a nontrivial satisfiable example, take any positive dimension and
`H(x,p) = |p|²`. On each momentum strip it is bounded and uniformly continuous,
and it is uniformly coercive. Then `C0=0`, cutoff `C1=1` works, the admissible
family contains exactly the zero function, and both viscosity inequalities hold
for it. Both uniqueness classes are inhabited by that function. More generally,
the existence conclusion itself constructs a solution in both classes. This
witness check is mathematical; no additional Lean witness file was created.

Every occurrence of a conditionally complete real extremum was checked:

- For fixed `p`, the spatial range of `H(x,p)` is nonempty (`x=0`) and bounded
  below by `bdd_ball` at radius `|p|+1`. Thus the `iInf` in coercivity is genuine.
- At momentum zero, `bdd_ball 1` bounds all `|H(x,0)|`; that range is nonempty.
  Hence `C0` is a genuine finite nonnegative supremum.
- For any nonnegative cutoff, `v ≡ -C0` is admissible: its only jets are zero
  and `-C0+H(x,0) ≤ 0`. Every admissible value is at most `C0`. Hence each
  evaluation supremum is genuine and lies in `[-C0,C0]`.

There is no integral in either statement or its defining predicates, and no
division by a potentially zero norm. No derivative of the solution is used in
the viscosity definition. The proof's derivative is used only on the full-measure
set where it exists, followed by a justified continuity/density argument.
Empty jet sets at individual points are permitted by the source; they do not
make the continuous whole-space solution condition universally empty.

For `n=0`, `E` has one point, not zero points. Its only momentum is zero and
both differentials contain it. The equation becomes the scalar identity
`u(0)=-H(0,0)`. The Perron supremum has that value, since its subsolutions are
the values between `-|H(0,0)|` and `-H(0,0)`. Coercivity at infinity has no
escaping momenta to test, which is geometrically appropriate in this case;
the uniqueness conclusion still has substantive algebraic content. Constants
and the endpoint `L=0` are included. No infinite-dimensional use of `finrank`,
missing exponent endpoint, or empty-domain shortcut occurs.

The listed traps concerning compact support on restricted measures,
`(L∞)*`, vector-valued duality, and weak compactness in `L1` are inapplicable:
these statements use none of those notions. The target space is explicitly
real and the domain explicitly finite-dimensional Euclidean. The target is
the full existence-and-uniqueness assertion for the designated Perron function,
not an auxiliary lemma, a conditional comparison axiom, or an already-assumed
uniqueness claim. Every hypothesis has an ordinary mathematical reading.

The recorded misprints in Theorem 1.31's surrounding Remark 1.21 do not change
this use of item (3). An incidental slip in the preceding Lemma 1.29 proof,
`chapter1-HJ.tex` line 1495, writes `H(x_n,φ(x_n))` in its left-hand inequality
where the touching test's gradient is required: `H(x_n,Dψ(x_n))`, with
`ψ(x)=φ(x)+|x-x0|²` from line 1478. Its limit is `H(x0,Dφ(x0))`, as printed on
the right of line 1495. It does not affect these target
statements. It is recorded here only, respecting the instruction to change no
other file; no silent source correction or registry edit was made.

## Mechanical checks and scope of validation

The worktree export's `inputs.sha` equals the current `project.input_hash`, so
`python3 -B tools/mfg.py coherence` used current exports without a rebuild.
It emitted **no warning or failure for this note or either target**, and no
nullary-`Prop` warning in their statement closures. The coercivity bundle is
parameterized by `H`; it is not a fixed theorem in disguise.

The command nevertheless exited 1 with eight project-wide synchronization
problems: stale book output for `Ball-Poincare-C1`, `Cylinder-Poincare-Wirtinger`,
`Cylinder-Spatial-Poincare-Wirtinger`, `Line-Sobolev-Translation-Characterization`,
and the three `Static-Viscosity-{Solution,Subsolution,Supersolution}` notes,
plus stale `docs/ledger.csv`. The three static-viscosity book outputs are
dependencies relevant to reading this material, so I checked the current Spec
definitions directly as described above; stale generated pages do not change
these definitions. Five warnings concern other papers' open tasks; the global
notice also reports 426 upstream declarations without notes. None is a
statement-specific mathematical warning here. No generated file was rewritten.

The current exported checker result for
`Challenges.PDEBase.HamiltonJacobi.PerronStaticUnique` records both named targets
as passed and none unproved. This audit inspected that evidence and the source;
it did not run a new Lean build or kernel replay. No audit/approval/review record
or git state was written. Only this comparison file was changed.

The required form check, run from this worktree with the exact requested tools
path, succeeded (exit 0):

```text
python3 'tools/mfg.py' audit-form reviews/Perron-Static-Uniqueness.codex.comparison.md
reviews/Perron-Static-Uniqueness.codex.comparison.md: the form is right (PASS).
```
