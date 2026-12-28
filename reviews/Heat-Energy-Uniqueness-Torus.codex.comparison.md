# Fidelity comparison: Heat-Energy-Uniqueness-Torus

Auditor: codex. Source premises below were written before opening the Lean or challenge; only citation-locating lines of the notes had been consulted. No other auditor's comparison was read.

## Source premises reconstructed first

Checked `literature/books/foundations/Evans2010.pdf`, §2.3.4, printed pp. 62–64. Standing assumptions: U is an open bounded subset of ℝⁿ with C¹ boundary, T>0, and real-valued solutions are considered on the closed space-time cylinder. The parabolic boundary is the initial face together with the lateral boundary. Theorem 10 on p. 63 treats an arbitrary fixed forcing f and prescribed parabolic boundary datum g: at most one solution in C²₁ of the closed cylinder solves u_t−Δu=f in its interior and has trace g. Here C²₁ means continuous u, spatial derivatives through order two, and first time derivative up to the boundary. Equivalently, for every pair u,v of such solutions with common forcing and common initial and lateral values, u=v. There is no assumption of a second time derivative and no energy inequality assumed as a premise. The proof uses the difference, E′=−2∫|Dw|² and E(0)=0. No existence assertion is supplied by that proof and no output constant is present.
The printed source does not state a periodic theorem. A one-dimensional interval is a restriction of its spatial setting; a periodic lift on the unit circle is an analogue requiring its own cancellation argument. All points in the conclusion are universally quantified, with no selected representative or existential solution.

Further source-convention check: Evans defines U_T=U×(0,T] on printed p. 52, explicitly including the terminal face. Thus “interior” in the initial reconstruction must be read as his parabolic interior, not only the open time cylinder. This endpoint convention was checked separately during comparison and is addressed below rather than silently identifying the two formulations. The displayed regularity symbols C²₁ (Theorem 10) and C² (Theorem 11) were checked on rendered source pages because the extracted text loses subscripts and bars.

Verdict: PASS
The initial-data uniqueness theorem matches the note and challenge, with genuine C²₁ derivative witnesses and common forcing. The energy argument proves equality on the full stated domain without an assumed energy inequality. The note correctly identifies this periodic result as an unprinted project lemma and carries the project-lemma tag.

## Binder and bundle inventory

Each of the twelve fields of each solution bundle has its own row. The quantified variables and domain hypotheses inside the derivative and equation fields are also listed; none is an additional theorem assumed through the bundle.

| Binder or hypothesis | Classification |
|---|---|
| Fixed cell [0,1], representing the one-dimensional unit torus | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| T : ℝ | source |
| hT : 0 < T | source |
| f : ℝ → ℝ → ℝ, common forcing | source |
| u : ClassicalSolution 0 1 T f | source |
| v : ClassicalSolution 0 1 T f | source |
| u.value : ℝ → ℝ → ℝ | source |
| u.dx : ℝ → ℝ → ℝ, first spatial derivative witness | source |
| u.dxx : ℝ → ℝ → ℝ, second spatial derivative witness | source |
| u.dt : ℝ → ℝ → ℝ, time derivative witness | source |
| u.cont : ContinuousOn (uncurry u.value) (Icc 0 T × Icc 0 1) | source |
| u.dx_cont : ContinuousOn (uncurry u.dx) (Icc 0 T × Icc 0 1) | source |
| u.dxx_cont : ContinuousOn (uncurry u.dxx) (Icc 0 T × Icc 0 1) | source |
| u.dt_cont : ContinuousOn (uncurry u.dt) (Icc 0 T × Icc 0 1) | source |
| u.has_dx : HasDerivAt (u.value t) (u.dx t x) x, for the binders immediately below | source |
| t : ℝ in u.has_dx | typing |
| ht : t ∈ Icc 0 T in u.has_dx | source |
| x : ℝ in u.has_dx | typing |
| hx : x ∈ Ioo 0 1 in u.has_dx | source |
| u.has_dxx : HasDerivAt (u.dx t) (u.dxx t x) x, for the binders immediately below | source |
| t : ℝ in u.has_dxx | typing |
| ht : t ∈ Icc 0 T in u.has_dxx | source |
| x : ℝ in u.has_dxx | typing |
| hx : x ∈ Ioo 0 1 in u.has_dxx | source |
| u.has_dt : HasDerivAt (fun s => u.value s x) (u.dt t x) t, for the binders immediately below | source |
| t : ℝ in u.has_dt | typing |
| ht : t ∈ Ioo 0 T in u.has_dt | source |
| x : ℝ in u.has_dt | typing |
| hx : x ∈ Icc 0 1 in u.has_dt | source |
| u.equation : u.dt t x − u.dxx t x = f t x, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| t : ℝ in u.equation | typing |
| ht : t ∈ Ioo 0 T in u.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| x : ℝ in u.equation | typing |
| hx : x ∈ Ioo 0 1 in u.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| s : ℝ in the time-function lambda of u.has_dt | typing |
| v.value : ℝ → ℝ → ℝ | source |
| v.dx : ℝ → ℝ → ℝ, first spatial derivative witness | source |
| v.dxx : ℝ → ℝ → ℝ, second spatial derivative witness | source |
| v.dt : ℝ → ℝ → ℝ, time derivative witness | source |
| v.cont : ContinuousOn (uncurry v.value) (Icc 0 T × Icc 0 1) | source |
| v.dx_cont : ContinuousOn (uncurry v.dx) (Icc 0 T × Icc 0 1) | source |
| v.dxx_cont : ContinuousOn (uncurry v.dxx) (Icc 0 T × Icc 0 1) | source |
| v.dt_cont : ContinuousOn (uncurry v.dt) (Icc 0 T × Icc 0 1) | source |
| v.has_dx : HasDerivAt (v.value t) (v.dx t x) x, for the binders immediately below | source |
| t : ℝ in v.has_dx | typing |
| ht : t ∈ Icc 0 T in v.has_dx | source |
| x : ℝ in v.has_dx | typing |
| hx : x ∈ Ioo 0 1 in v.has_dx | source |
| v.has_dxx : HasDerivAt (v.dx t) (v.dxx t x) x, for the binders immediately below | source |
| t : ℝ in v.has_dxx | typing |
| ht : t ∈ Icc 0 T in v.has_dxx | source |
| x : ℝ in v.has_dxx | typing |
| hx : x ∈ Ioo 0 1 in v.has_dxx | source |
| v.has_dt : HasDerivAt (fun s => v.value s x) (v.dt t x) t, for the binders immediately below | source |
| t : ℝ in v.has_dt | typing |
| ht : t ∈ Ioo 0 T in v.has_dt | source |
| x : ℝ in v.has_dt | typing |
| hx : x ∈ Icc 0 1 in v.has_dt | source |
| v.equation : v.dt t x − v.dxx t x = f t x, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| t : ℝ in v.equation | typing |
| ht : t ∈ Ioo 0 T in v.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| x : ℝ in v.equation | typing |
| hx : x ∈ Ioo 0 1 in v.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| s : ℝ in the time-function lambda of v.has_dt | typing |
| hu : ∀ t ∈ Icc 0 T, Periodic (u.value t) 1 ∧ Periodic (u.dx t) 1 | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| t : ℝ in hu | typing |
| ht : t ∈ Icc 0 T in hu | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| x : ℝ in Periodic (u.value t) 1 (value at x+1 equals value at x) | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| x : ℝ in Periodic (u.dx t) 1 (derivative witness at x+1 equals that at x) | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| hv : ∀ t ∈ Icc 0 T, Periodic (v.value t) 1 ∧ Periodic (v.dx t) 1 | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| t : ℝ in hv | typing |
| ht : t ∈ Icc 0 T in hv | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| x : ℝ in Periodic (v.value t) 1 (value at x+1 equals value at x) | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| x : ℝ in Periodic (v.dx t) 1 (derivative witness at x+1 equals that at x) | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| hinitial : ∀ x ∈ Icc 0 1, u.value 0 x = v.value 0 x | source |
| x : ℝ in hinitial | typing |
| hx : x ∈ Icc 0 1 in hinitial | source |
| t : ℝ in the conclusion | source |
| ht : t ∈ Icc 0 T in the conclusion | source |
| x : ℝ in the conclusion | ruled (plan.md section 7, project lemmas; section 14, periodic setting; proof below) |
| Currying real coordinate functions and uncurry in continuity assertions | typing |

## Source against note; note against Lean

Checked `vault/PDEBase/Parabolic/Heat-Energy-Uniqueness-Torus.md`, `lean/PDEBase/Parabolic/EnergyUniquenessTorus.lean:33`, `Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.lean:26`, and every field in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40`.

The source uses a bounded Euclidean domain and prescribed lateral Dirichlet data. The note plainly states that Evans supplies background, not a printed periodic theorem. Its replacement is a one-dimensional period cell, periodic value and first-spatial-derivative witnesses, and equality at all real representatives in the conclusion. No unmentioned higher-dimensional claim is made. `hu` and `hv` quantify over all t∈[0,T], independently of the equality-of-data premise. Periodicity is stated on all of ℝ, not just as an equality of the two endpoints; this is what lets the conclusion extend from the cell to every real x.

The regularity is checked on the closed cell only. In particular, the formal statement does not additionally require a globally periodic second-derivative witness or assert that an arbitrary external forcing is a smooth function on the quotient. Smooth periodic classical solutions certainly fit, but the literal class can be larger at a second-derivative seam. The note's expanded Statement accurately gives this class; uniqueness still holds on it by the first-derivative boundary cancellation. It would be inaccurate to infer unasserted global second-order regularity from the bundle alone.

The source's C²₁ regularity is represented by continuity of value, dx, dxx and dt, together with their derivative relations. There is no joint C² field, hence no spurious requirement of a mixed derivative or second time derivative. Taking two solutions rather than asserting an existential unique solution expresses precisely the at-most-one assertion proved by Evans's energy calculation. Arbitrary f is allowed, but any solution forces f to equal its continuous derivative difference on the open cylinder; the theorem does not promise such a solution exists.

Endpoint qualification: the literal equation field is imposed only for 0<t<T, whereas Evans's U_T includes T. Without continuity of the supplied f, these are not identical solution predicates: u=0 and f(t,x)=0 for t<T but f(T,x)=1 exhibits the distinction. The note explicitly states its open-time quantifier, and the specification convention is recorded in `docs/SPEC_CHANGES.md`, 4 December 2026, and in the spec docstring at line 27. This is a harmless strengthening of this uniqueness theorem, not a claim that the two predicates are identical. For a pair u,v the common forcing cancels on the open cylinder, their difference solves the homogeneous equation, and continuity extends that difference equation to the faces. The energy argument below therefore proves exactly the larger class stated. The result is invariant under changing f on unused faces or outside the cell. This qualification is part of this passing verdict.

## Independent proof and witness dependence

Let w=u−v. Its continuous derivative witnesses give w_t=w_xx on the open cylinder. Define E(t)=∫w(t,x)² dx over the spatial interval. Joint continuity on a compact rectangle supplies integrability and domination for differentiating under the integral. For 0<t<T,

E′(t)=2∫w w_t=2∫w w_xx=2[w w_x]−2∫w_x².

Periodicity of both w and w_x makes [w w_x] at 1 and 0 cancel. Consequently E is nonincreasing. The common initial data give E(0)=0, while E≥0. Thus E(t)=0 for all t∈[0,T], including T by continuity. A continuous function on a nondegenerate interval with zero squared integral is zero at every point, including endpoints. For each real x, choose its representative y∈[0,1); periodicity transfers w(t,y)=0 to w(t,x)=0. This proves the project lemma on all stated representatives, not only on the period cell.

No constant or solution is existentially quantified in this theorem. The solutions are arbitrary independently supplied bundles satisfying the data hypotheses. Equality holds for every permitted t and x; it is not almost-everywhere equality or equality after choosing a representative. Bounds used to justify integral differentiation may depend on the particular continuous fields and compact cylinder; the conclusion makes no uniform-constant assertion. The proof assumes neither energy monotonicity nor the reflected-pairing identity: both are consequences of the derivative and boundary conditions.

## Definition checks and non-vacuity

Definition body: PASS. All twelve `ClassicalSolution` fields are actual function data, continuity, derivative existence or the PDE. The derivative witnesses are tied to the value by `has_dx`, `has_dxx` and `has_dt`; their uniqueness on the tested slices and continuity fix their traces on the nondegenerate closed rectangle.

Carrier/type: PASS for this theorem's positive T and nondegenerate spatial interval. The structure permits globally defined real functions but controls them only on the stated slices. Values and witnesses outside those slices are not asserted to be derivatives or to solve the PDE. Empty/degenerate cylinders admitted by the bare structure cannot make this theorem vacuous, because its inequalities exclude them.

Representative independence: PASS in the appropriate pointwise sense. These are actual functions, not quotient classes. Changing a value on the controlled domain changes the asserted function; the theorem does not incorrectly treat that as an almost-everywhere equivalence. Changing unconstrained external extensions cannot change equality on the controlled domain. For the periodic case, integer-shift independence of the values follows from the explicit periodicity hypotheses.

Characterization: PASS for the literal C²₁ class stated in the note, with the open-time equation qualification above. It is not asserted to characterize globally C² functions. Any function with the stated partial derivatives can supply these witnesses; no theorem-sized side condition is hidden in the bundle. The 1 December and 4 December specification entries describe precisely these choices.

Arbitrary-choice dependence: PASS. The theorem compares only `value`; it never recovers a solution through `Classical.choose` or a default derivative. Possible arbitrary extensions of derivative witnesses beyond their specified domain have no role in the proof. On the tested domain the derivative links and continuity determine the needed values.

`zeroSolution` at `lean/PDEBase/Parabolic/EnergyUniqueness.lean:88` explicitly fills every field with zero functions, constant-continuity proofs and genuine constant derivative proofs. With u=v it satisfies all the theorem's premises, including either initial or terminal equality. This is an inspected Lean witness, not an assumed inhabitation result. The nonconstant mode exp(−4π²t) cos(2πx) gives a further smooth periodic homogeneous solution with periodic first derivative; taking both bundles to represent it satisfies the data hypotheses.
A time-only function abs(t−T/2)^(3/2), with its continuous first time derivative as f and zero spatial derivatives, also fits the intended class but need not have a second time derivative. Thus the removal of the old joint-C² restriction has mathematical content.

## Mechanical checks, readability and known traps

`mfg.py coherence` emitted no parameter-free-Prop warning or other semantic warning naming this target. The first run failed on stale generated book and status editions. A later `coherence --upstream` run also reported a stale ledger, and listed the repository-wide backlog of 368 upstream declarations without notes; no displayed example named this target. These diagnostics were not repaired. The whole `ClassicalSolution` structure was inspected: its fields contain no energy inequality, backwards uniqueness axiom or disguised fixed proposition. This report does not claim a new build, axiom check or kernel replay.

The theorem and challenge signatures were compared as text and are identical after whitespace normalization. The challenge imports only Mathlib and the solution specification, not the solution theorem. The prose expands the regularity fields and spells out all domains, so no opaque bundle conceals an added mathematical assumption. The target is actual equality of arbitrary solutions with common data, not a conditional energy identity offered in place of uniqueness.

There is no compact-support claim, dual identification, weak L¹ subsequence assertion, or abstract vector-valued target here. The solutions and energy are real-valued. Derivative existence is expressed by `HasDerivAt`; no totalized `deriv` or `fderiv` can silently turn a nonexistent derivative into zero in the statement. The energy integrals used in the proof have continuous integrands on compact nondegenerate intervals, hence are genuine, finite integrals. Neither a junk integral nor division by zero can supply uniqueness. This comparison is checked with `mfg.py audit-form`; no audit-record command or git write is performed.
