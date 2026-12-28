# Fidelity comparison: Harmonic-Unimodal-No-Critical-Points

## Premises recorded before reading the statement or Lean

The front matter has `sources: []` and the `project-lemma` tag. The Fidelity
section explicitly says no printed source states this form and identifies a
private formalization, not an available bibliographic source. Thus there are
no printed premises, quantifiers or standing conventions to reconstruct from
`literature/`, and no citation to verify there. Kneser–Radó–Choquet is context,
not an identified theorem being transcribed. This audit uses the project-lemma
rule in plan.md section 7 and must supply its own mathematical justification.
Only the front matter and Fidelity section were read before this record.

The intended claim indicated by those descriptions is: universally over
complex functions f holomorphic on the open unit disc and real functions u
continuous on its closure, if u equals Re f on the disc and its boundary
restriction is nonconstant and unimodal, then at every point of the open disc
the complex derivative of f is nonzero. No regularity of Im f at the boundary,
no strict monotonicity on the arcs, and no conditions outside the closed disc
should be needed. Unimodality means one increasing arc and one decreasing arc
in a circular parametrization, with plateaus permitted. The conclusion has
no selected constant or existential witness. This is a reconstruction of the
project's intended mathematical problem, not an attribution to a printed source.

## Verdict and correspondence

Verdict: PASS

The mathematical Statement is true as written and agrees with
`lean/PDEBase/Elliptic/HarmonicUnimodalNoCriticalPoints.lean:309` and
`Challenges/PDEBase/Elliptic/HarmonicUnimodalNoCriticalPoints.lean:25`.
This verdict is for the statement; the explanatory proof sketch has a
nonblocking error about equal arc lengths, documented below with a counterexample.
The note openly identifies a project lemma, so no unverified printed-source
correspondence or coverage is claimed. Its own proof justification follows.

The production and challenge signatures have the same f, u, four hypotheses,
z₀ and membership premise, and the same conclusion. The challenge imports
only Mathlib and `PDEBase.Spec.Elliptic.Unimodal`; it does not import the solution.
The JSON configuration names this exact target and the intended solution module.
The shared specification is logged in `docs/SPEC_CHANGES.md`, 19 December 2026.

## Binder and hypothesis table

There is no printed source. Substantive premises use the project-lemma ruling
in plan.md section 7; none is silently attributed to a source. In the expansion
of hu_uni below, S means `sphere (0 : ℂ) 1` and h(t) means u(γ(Circle.exp t)).

| Binder or hypothesis | Classification | Meaning and scope |
| --- | --- | --- |
| f : ℂ → ℂ | ruled (plan.md section 7, project lemmas) | Universally quantified holomorphic function, represented by an ambient total function. |
| u : ℂ → ℝ | ruled (plan.md section 7, project lemmas) | Universally quantified continuous extension of its real part. |
| hf : DifferentiableOn ℂ f (ball 0 1) | ruled (plan.md section 7, project lemmas) | Complex differentiability throughout the open disc. |
| z : ℂ in hf | typing | Universally quantified point. |
| z ∈ ball 0 1 in hf | ruled (plan.md section 7, project lemmas) | Differentiability within the disc. |
| hu_cont : ContinuousOn u (closedBall 0 1) | ruled (plan.md section 7, project lemmas) | Continuous real extension including the boundary. |
| z : ℂ in hu_cont | typing | Universally quantified point. |
| z ∈ closedBall 0 1 in hu_cont | ruled (plan.md section 7, project lemmas) | Continuity within the closed disc. |
| hu_re : ∀ z ∈ ball 0 1, u z = (f z).re | ruled (plan.md section 7, project lemmas) | Equality of the two real functions on the open disc. |
| z : ℂ in hu_re | typing | Universally quantified point of the displayed equality. |
| z ∈ ball 0 1 in hu_re | ruled (plan.md section 7, project lemmas) | Equality only in the open disc; f need not extend continuously to its boundary. |
| hu_uni : IsUnimodalOn u S | ruled (plan.md section 7, project lemmas) | Nonconstant unimodal boundary values, expanded below. |
| z₀ : ℂ | ruled (plan.md section 7, project lemmas) | Arbitrary point in the conclusion, not selected from the data. |
| hz₀ : z₀ ∈ ball 0 1 | ruled (plan.md section 7, project lemmas) | The conclusion is interior nonvanishing. |
| IsUnimodalOn parameter X := ℂ | typing | Instantiated ambient carrier. |
| IsUnimodalOn instance TopologicalSpace ℂ | typing | Standard complex topology. |
| IsUnimodalOn parameter g := u | typing | Instantiated real boundary function. |
| IsUnimodalOn parameter S := sphere 0 1 | typing | Instantiated domain subset. |
| ∃ p : ℂ in hu_uni | ruled (plan.md section 7, project lemmas) | First nonconstancy witness. |
| p ∈ S | ruled (plan.md section 7, project lemmas) | It lies on the boundary. |
| ∃ q : ℂ in hu_uni | ruled (plan.md section 7, project lemmas) | Second nonconstancy witness. |
| q ∈ S | ruled (plan.md section 7, project lemmas) | It lies on the boundary. |
| u p ≠ u q | ruled (plan.md section 7, project lemmas) | Rules out constant boundary data. |
| ∃ γ : Circle ≃ₜ S | ruled (plan.md section 7, project lemmas) | A homeomorphic parametrization of the entire boundary. |
| γ.toFun : Circle → S | typing | Forward map in the upstream bundle. |
| γ.invFun : S → Circle | typing | Inverse map in that bundle. |
| γ.left_inv | ruled (plan.md section 7, project lemmas) | Inverse law at every circle point. |
| γ.right_inv | ruled (plan.md section 7, project lemmas) | Inverse law at every point of S. |
| γ.continuous_toFun | ruled (plan.md section 7, project lemmas) | Continuity of the parametrization. |
| γ.continuous_invFun | ruled (plan.md section 7, project lemmas) | Continuity of its inverse. |
| ∃ θ₀ : ℝ | ruled (plan.md section 7, project lemmas) | Angle separating the two monotone arcs. |
| 0 < θ₀ | ruled (plan.md section 7, project lemmas) | First arc is nondegenerate. |
| θ₀ < 2 * Real.pi | ruled (plan.md section 7, project lemmas) | Second arc is nondegenerate. |
| t : ℝ in h(t) | typing | Real angle parameter. |
| MonotoneOn h (Icc 0 θ₀) | ruled (plan.md section 7, project lemmas) | Weak increase on the first closed arc. |
| a : ℝ in MonotoneOn | typing | Universally quantified real parameter. |
| b : ℝ in MonotoneOn | typing | Universally quantified real parameter. |
| a ∈ Icc 0 θ₀ in MonotoneOn | ruled (plan.md section 7, project lemmas) | First parameter lies in the stated closed arc. |
| b ∈ Icc 0 θ₀ in MonotoneOn | ruled (plan.md section 7, project lemmas) | Second parameter lies in the stated closed arc. |
| a ≤ b in MonotoneOn | ruled (plan.md section 7, project lemmas) | Ordered parameters for the monotonicity implication. |
| AntitoneOn h (Icc θ₀ (2 * Real.pi)) | ruled (plan.md section 7, project lemmas) | Weak decrease on the complementary closed arc. |
| a : ℝ in AntitoneOn | typing | Universally quantified real parameter. |
| b : ℝ in AntitoneOn | typing | Universally quantified real parameter. |
| a ∈ Icc θ₀ (2 * Real.pi) in AntitoneOn | ruled (plan.md section 7, project lemmas) | First parameter lies in the stated closed arc. |
| b ∈ Icc θ₀ (2 * Real.pi) in AntitoneOn | ruled (plan.md section 7, project lemmas) | Second parameter lies in the stated closed arc. |
| a ≤ b in AntitoneOn | ruled (plan.md section 7, project lemmas) | Ordered parameters for the monotonicity implication. |
| Coercion from γ's subtype-valued output to ℂ | typing | Selects its underlying boundary point. |

There are no project-defined structures hiding further assumptions.
`IsUnimodalOn` is the only substantive project predicate in the statement
closure; all its clauses are displayed above. `Homeomorph` is upstream,
but its fields are also accounted for. The standard real/complex structures
and subtype topologies introduce no extra analytic conditions.

## Independent proof sketch under the project-lemma ruling

Write v(e^{it}) = u(e^{it}). It is continuous and nonconstant. The homeomorphism
in unimodality selects two distinct boundary points A and B at a minimum and
maximum, with v increasing from A to B along one arc and decreasing back to A
along the other. Circle homeomorphisms preserve circular order up to reversal;
thus in the actual angular coordinate v is monotone on these two arcs after
possibly exchanging the orientation. Its periodic angular trace is continuous
and of bounded variation.

Let μ = dv be its signed Stieltjes measure for one positively oriented turn.
It has total mass zero. Its positive and negative parts lie on complementary
arcs between A and B (interchange their labels if necessary), each with mass
max v − min v > 0. Continuity means μ has no atoms, in particular none at A
or B. Choose a real affine linear function L on the complex plane that
vanishes on the chord AB, is positive on the arc carrying the positive part,
and negative on the arc carrying the negative part. Then

    ∫ L(e^{it}) dμ(t) > 0.

Strictness holds even for plateaus or singular continuous variation: each
part has positive mass on its open arc, where its signed contribution is
strictly positive. If both first Fourier coefficients of v vanished, integration
by parts on the circle would give

    ∫ cos(t) dμ(t) = ∫ sin(t) v(e^{it}) dt = 0,
    ∫ sin(t) dμ(t) = −∫ cos(t) v(e^{it}) dt = 0.

Together with μ(total) = 0, these equalities would make the integral of the
affine function L zero, a contradiction. Thus v has a nonzero first harmonic.

For holomorphic f in the disc, with continuous boundary extension of Re f,
its power series on circles of radius r < 1 gives

    ∫₀²π u(r e^{it}) cos(t) dt = π r Re f′(0),
    ∫₀²π u(r e^{it}) sin(t) dt = −π r Im f′(0).

Continuity on the compact closed disc gives uniform radial convergence as
r tends to 1. Hence f′(0) = 0 would make both boundary coefficients vanish,
contradicting the previous paragraph. No boundary extension of Im f is used.

For arbitrary z₀ in the disc set T(ζ) = (ζ + z₀)/(1 + conjugate(z₀) ζ).
Its denominator is nonzero on the closed disc since the modulus of the
second term is at most |z₀| < 1. It is a disc automorphism, maps 0 to z₀,
and restricts to a circle homeomorphism. Apply the origin argument to f ∘ T
and u ∘ T; unimodality transfers by composing parametrizations with the
inverse boundary homeomorphism. The chain rule gives

    (f ∘ T)′(0) = f′(z₀) (1 − |z₀|²) ≠ 0,

so f′(z₀) ≠ 0. This proves exactly the intended generality, including weak
monotonicity and continuity of only the real part at the boundary.

## Note against Lean; dependencies and nonvacuity

Because the disc is open, `DifferentiableOn ℂ f (ball 0 1)` gives ordinary
`DifferentiableAt ℂ f z₀` under hz₀. Thus the totalized `deriv` is the actual
complex derivative, not its zero fallback. Likewise u is genuinely harmonic
inside, since it equals Re f on an open neighborhood of every interior point.
The gradient equivalence in the prose is therefore valid. The final statement
does not assume the conclusion, an equivalent noncriticality property, or
any argument-free proposition.

There is no existential constant in the conclusion: the assertion holds
for every z₀, with all f and u satisfying the hypotheses. The unimodality
witnesses may depend on u and its boundary set; they impose no uniform
parametrization across functions. Auxiliary A, B and L above depend on the
boundary data, and T depends on z₀; none is claimed to be universal.

Take f(z) = z and u(z) = Re z. With γ(w) = −w and θ₀ = π the boundary trace
is −cos t. It increases then decreases, and the values at −1 and 1 differ.
All hypotheses hold, and f′ = 1. This is an explicit mathematical witness,
not a claim that a new Lean witness was compiled during this audit.
Constant f fails the nonconstancy premise. Ambient total functions are
harmless: values of f outside the disc, and of u outside the closed disc,
do not affect the assertion.

The restriction to the open disc is substantive. For example,
f(z) = i(1 − z)² has f′(1) = 0, while its boundary real part is
v(t) = 2 sin t − sin(2t). Its angular derivative is
2(1 − cos t)(2 cos t + 1): v increases from its minimum at 4π/3 through
the identified angle 0 to its maximum at 2π/3, and decreases on the other
arc. Thus it is nonconstant and unimodal, despite the boundary critical
point. Both the note and Lean correctly restrict z₀ to the open disc.

There is no junk integral or division in the target or in `IsUnimodalOn`.
In the independent justification all ordinary integrals have continuous
integrands on a compact interval and the Stieltjes measure is finite;
the only rational denominator is nonzero on its domain. The statement is
readable planar complex analysis, with no irrelevant ambient abstraction.
It is the full advertised nonvanishing theorem, not merely the origin lemma
or a statement assuming a harmonic conjugate already known to be noncritical.
The four known traps concerning support, L∞ duality, vector spaces and L¹
compactness do not apply.

## Nonblocking correction to the note's proof idea

The note says a level c can be chosen so the strict superlevel and sublevel
sets have equal length. Plateaus make this false. For the continuous unimodal
boundary function v(e^{it}) = max(cos t − 1/2, 0), the positive arc has length
2π/3 and the zero plateau has length 4π/3. At c = 0 the strict lengths are
2π/3 and 0; for 0 < c < 1/2 the superlevel length is less than 2π/3 and the
sublevel length exceeds 4π/3. At or outside the range endpoints the lengths
are again unequal. There is no equal-length level.

This is a counterexample to that sentence, not to the theorem: these data
are continuous, nonconstant and unimodal, and the proof above covers them.
The implementation at
`lean/PDEBase/Elliptic/HarmonicUnimodalNoCriticalPoints.lean:41` uses a median
whose two strict level-set lengths are each at most π, not necessarily equal.
The prose should say this weaker condition and allow the level plateau.
No note was edited because the requested scope permits comparison files only.

## Mechanical checks and scope

`mfg.py coherence` printed no argument-free-Prop warning. The existing export's
local statement closure contains this theorem, `IsUnimodalOn`, and its
generated theorem helper `IsUnimodalOn._proof_1`. The predicate has arguments;
there is no fixed claim disguised as an assumed definition.

The command exited unsuccessfully because `docs/ledger.csv` is stale. Its
statement-specific warning was that Harmonic-Unimodal-No-Critical-Points is
proved but task HARMONIC-UNIMODAL-NO-CRITICAL-POINTS is claimed. This is task
bookkeeping, not an additional mathematical hypothesis. The aggregate warning
also reports 398 upstream declarations without notes. For this theorem the
export lists `deriv`, `DifferentiableOn`, `Complex` and `Metric.sphere` as
unnoted upstream entries; the definition additionally has the standard circle,
topology and homeomorphism entries detailed in its separate comparison.
Their meanings have been checked directly; this documentation backlog is
not a hidden proposition. No records were repaired.

No other system's comparison or seeded-test expectation was read. No build,
audit recording or git-writing command was run. This verdict addresses
mathematical fidelity, not a fresh compilation or kernel replay. The completed
comparison was checked with `mfg.py audit-form`.
