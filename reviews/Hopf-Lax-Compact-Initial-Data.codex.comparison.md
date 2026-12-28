# Compact initial data Hopf–Lax formula — Codex fidelity comparison

## Source premises reconstructed before the lead auditor opened the note or Lean

The source is Tran, Corollary 2.37, in
`literature/books/Tran2021/chapter2-HJ.tex:1439–1455`, with the preceding
construction at lines 1382–1437 and Theorem 2.26 at lines 859–894. The lead auditor
read these passages and wrote this reconstruction before opening this note, its
Lean module, or its challenge. An initial delegated source pass had only located
Theorem 2.26; this reconstruction supersedes that incomplete pass.

The space is Euclidean `ℝⁿ`. The Hamiltonian is an everywhere-finite function
`H : ℝⁿ → ℝ`, independent of position, convex and superlinear:
`H(p)/|p| → +∞` as `|p| → ∞`. Its Lagrangian is `L = H*`.
The initial function `u₀ : ℝⁿ → ℝ` is bounded and uniformly continuous.
For every compact set `K ⊆ ℝⁿ`, the singular initial data equal `u₀` on `K`
and `+∞` outside `K`. The source does not state that `K` is nonempty.
For every `x ∈ ℝⁿ` and `t ≥ 0`, it asserts that the solution is
`min_{y∈K} φʸ(x,t)`.

For `t > 0`, `φʸ(x,t) = t L((x−y)/t) + u₀(y)`. At `t = 0`, its intended
extended-real value is `u₀(y)` when `x=y` and `+∞` otherwise
(`chapter2-HJ.tex:1414–1420`). This separate definition is essential: it is
not division by zero. For nonempty compact `K` and positive time the minimum
is attained at a point of `K`; this point may depend on `K`, `H`, `u₀`, `x`,
and `t`. No uniqueness or choice of a continuous family of minimizers is asserted.
For the empty set, the infimum convention gives `+∞`, but an attained minimum
has no witness; that is an unmentioned edge case in the source's wording.

The corollary describes a PDE solution and its initial trace, not only existence
of a minimizer of a continuous cost on a compact set. The context explicitly
invokes the evolutionary infimum-stability analogue and a singular-data
approximation argument (`chapter2-HJ.tex:1423–1431`). BUC means bounded uniformly
continuous (`chapter1-HJ.tex:307–310`). The bibliography key
`tranHamiltonJacobiEquationsTheory2021` names this book; the local registry
identifies the checked source as the author's manuscript.

## Verdict and scope

Verdict: PASS

The two positive-time, nonempty-compact-set formula statements faithfully express
the restricted result named in the title and Statement. They are not a
formalization of the source's singular-data PDE solution assertion. This scope
is expressly authorized by `docs/TRAN2021_PLAN.md:395` and `:410`, which request
Corollary 2.37 as identities rather than its heuristic solution claim, and
satisfies the stepping-stone rule in `plan.md` section 7: the restriction is
visible in the title, Statement, and Fidelity. The source's `t=0` claim and
empty-set case are not proved and must not be counted as coverage of the full
corollary. The note explicitly says that `t=0` is not stated. I checked the
reported source imprecision against `docs/inventories/Tran2021.md:116` and the
actual source discussion; the inventory is not a substitute for that reading.

There is a false subsidiary explanation in Fidelity item 3: it says every
infimum exists in `ℝ ∪ {+∞}`. For example, `{−k : k∈ℕ}` has no lower bound
in this ordered set, hence no infimum there. Adding a top does not add
negative infinity. This sentence should instead cite the lower bound supplied
by the compact minimum. It does not invalidate either displayed Statement or
permit a junk value in the Lean theorem: both the mathematical proof and Lean
supply a finite attained minimum before using the infimum. This audit passes
the stated theorems, not the incorrect general explanation about the carrier.

## Source against note and note against Lean

`lean/PDEBase/HamiltonJacobi/HopfLaxEnvelope.lean:363` asserts that the real
`sInf` of the image of `K` under the cost belongs to that image and is a lower
bound. This is precisely a least element, so actual attainment is included.
At line 385 its coercion to `WithTop ℝ` equals the infimum of the extended
cost over every point of Euclidean space. The signatures agree with
`Challenges/PDEBase/HamiltonJacobi/HopfLaxEnvelope.lean:54` and `:67`.
The Statement names compactness, nonemptiness, convexity, continuity on `K`,
positive time, and the correct `+∞` extension. `t⁻¹ • (x−y)` is `(x−y)/t`
in Euclidean vector notation. No assumption that the desired minimizer exists
is smuggled into the hypotheses.

The source fixes `L=H*` with `H` convex and superlinear, and starts with a
BUC function `u₀`. The formalized minimization identities only need finite
convex `L` and continuity of `u₀` on `K`; the note accurately discloses these
generalizations. The function is finite on `K`, and is infinite outside `K`;
it is not a compactly supported real-valued datum. The challenge module's
phrase “compactly supported data” should be read through its explicit
statements; a zero extension would be a different, generally false identity.

For example with `K={0}`, `u₀(0)=1`, `L=0`, `x=0`, and `t=1`, the stated
extended cost has infimum one. Replacing `+∞` outside `K` by zero would give
zero. This checks that the formal definition characterizes the intended
singular data, rather than merely agreeing with it on `K`.

## Binder and hypothesis table

Every row applies to both targets unless a target is singled out. Project-defined
structures or bundles do not occur in these statements. In particular the
other definitions imported by the proof module do not occur in the targets.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, finite Euclidean dimension | standing |
| `L : EuclideanSpace ℝ (Fin n) → ℝ`, an arbitrary finite Lagrangian instead of a specified conjugate | ruled (plan.md section 14, Euclidean convex analysis; independent proof below) |
| `hL_conv : ConvexOn ℝ Set.univ L`, convexity of the Lagrangian on all of Euclidean space | source |
| `K : Set (EuclideanSpace ℝ (Fin n))`, the admissible compact set | source |
| `hK_comp : IsCompact K` | source |
| `hK_ne : K.Nonempty`, restriction to a nonempty compact set | ruled (plan.md section 7, stepping-stone rule; nonempty case explicit in Statement) |
| `u₀ : EuclideanSpace ℝ (Fin n) → ℝ`, initial values before extension | source |
| `hu₀_cont : ContinuousOn u₀ K`, weakening BUC to continuity on the minimizing set | ruled (plan.md section 14, Euclidean compact minimization; independent proof below) |
| `x : EuclideanSpace ℝ (Fin n)`, the arbitrary evaluation point | source |
| `t : ℝ`, evaluation time | source |
| `_ht : 0 < t` in `hopfLax_compact_isLeast`, restricting to the positive-time formula | ruled (plan.md section 7, stepping-stone rule; positive-time scope explicit in Statement and Fidelity) |
| `ht : 0 < t` in `hopfLax_compact_eq_iInf_withTop`, same restriction | ruled (plan.md section 7, stepping-stone rule; positive-time scope explicit in Statement and Fidelity) |
| `y` in the real cost image, ranging over `K` through image membership | source |
| `y` under the global `iInf`, every point of Euclidean space | source |
| Membership test `y ∈ K` in the extended datum | source |
| Decidability of membership supplied by `open Classical` | typing |
| Coercion of finite real costs and the real minimum into `WithTop ℝ` | typing |
| Real scalar, norm, topology and finite Euclidean-space instances of the standard operators | typing |

`IsLeast` uses ordinary set membership and the lower-bound relation: in these
conclusions it requires an actual `y₀∈K` with value equal to the minimum, and
requires that value be no greater than the cost at every `y∈K`. These are
conclusions, not extra assumptions. The second conclusion includes the branch
outside `K` with value top and the branch inside `K` with the finite initial
value. There are no unlisted project bundle fields or regularity predicates.

## Independent proof, witnesses and generality

Fix the data, `x`, and `t>0`. A finite convex function on finite-dimensional
Euclidean space is continuous everywhere. The map
`f(y)=tL(t⁻¹(x−y))+u₀(y)` is consequently continuous on `K`. A continuous
real-valued function on a nonempty compact set attains its minimum at some
`y₀∈K`. Its compact image is nonempty and bounded below, so its real `sInf`
is precisely `f(y₀)`, not an arbitrary conditional-infimum value. This proves
the first statement without superlinear growth or uniform continuity of `u₀`.
The generality serves exactly the compact-envelope identity in this book.

For the second statement, the extended cost is `f(y)` for `y∈K` and `+∞`
otherwise. It is everywhere at least the finite number `f(y₀)`, and it equals
that number at `y₀`. Hence this number is its genuine infimum. This proof
also covers zero-dimensional Euclidean space; then nonempty `K` is necessarily
the singleton. No vacuous large-norm filter is involved in these targets.

The minimizer may depend on `L`, `u₀`, `K`, `x` and `t`, as in the source.
No uniqueness, uniform compact set of minimizers, continuous selector, or
constant independent of the data is asserted. Its value depends only on the
data, not on the chosen minimizer. The formal statements use `sInf` and
`IsLeast`, so they do not install a `Classical.choose` minimizer as a definition.

## Definitions and traps

For the expressions used here, the body of the cost passes: the sign, factor
`t`, and velocity scaling agree with the source. The carrier passes on these
hypotheses: the compact minimum is real, and the extended cost takes values in
`WithTop ℝ`. Although this carrier does not have arbitrary mathematical infima,
this particular family has a finite least element. Its Lean totalized infimum
therefore agrees with the mathematical infimum. The extension body passes:
it is exactly `u₀` on `K` and top elsewhere, not a zero outside the support.
Representative independence passes: all functions are pointwise, not almost-
everywhere equivalence classes. Choice independence passes: classical
membership decidability cannot affect either branch's value, and every
minimizer has the same real value.

Positive time prevents the reciprocal from using its zero fallback. Extending
the displayed positive-time cost to `t=0` by Lean's `0⁻¹=0` would be wrong
for the source trace: take `K={0}`, `L(v)=|v|²/2`, `u₀(0)=0` and `x=1`.
That substitution yields zero, whereas the singular datum is `+∞` at `x=1`.
The targets correctly assume `t>0`; they do not silently prove an initial
trace by this substitution. The fact `_ht` is unused in the compactness proof
only reflects that a totalized cost is continuous even at time zero; it is
not evidence for the source's time-zero interpretation.

For `K=∅`, there is no real minimum. The source's displayed “min” needs an
extended-infimum convention or a nonemptiness qualification; the formal
statement explicitly chooses the nonempty case. Thus its hypotheses are
satisfiable and necessary for an attained real minimum. Examples are
`L=0`, `K={0}`, `u₀=0`, `t=1`, where both sides are zero, or a quadratic
`L` and a closed ball `K`. No integrals or derivatives occur. The usual
restricted-measure compact-support trap, dual-space trap, vector target-space
regularity trap, and L¹ weak-compactness trap have no role here.

The natural-language hypotheses are readable and the permitted weakened
hypotheses are justified above. This is a meaningful formula and attainment
result, explicitly marked as less than the source's PDE solution corollary.
`mfg.py coherence` reported 1129 notes, zero problems, and no mechanical
warnings about hidden fixed propositions. No theorem proof or audit record
was changed and no fresh kernel replay is claimed. `mfg.py audit-form`
was run on the completed comparison.
