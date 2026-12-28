# Fidelity comparison: Heat-Backwards-Uniqueness-Interval

Auditor: codex. Source premises below were written before opening the Lean or challenge; only citation-locating lines of the notes had been consulted. No other auditor's comparison was read.

## Source premises reconstructed first

Checked `literature/books/foundations/Evans2010.pdf`, §2.3.4, printed pp. 62–64. Standing assumptions: U is an open bounded subset of ℝⁿ with C¹ boundary, T>0, and real-valued solutions are considered on the closed space-time cylinder. The parabolic boundary is the initial face together with the lateral boundary. Theorem 11 on p. 64 assumes every pair u,v in joint C² of the closed cylinder satisfying the homogeneous heat equation, with the same lateral datum g throughout the time interval, and u(x,T)=v(x,T) for every x in U. It concludes equality throughout the open cylinder; continuity extends it to the closure. Initial equality is explicitly not assumed. The proof differentiates the energy twice and establishes logarithmic convexity. There is no forcing, no assumed energy estimate, and no output constant. Replacing joint C² by C²₁ is a substantive regularity generalization to justify separately.
The printed source does not state a periodic theorem. A one-dimensional interval is a restriction of its spatial setting; a periodic lift on the unit circle is an analogue requiring its own cancellation argument. All points in the conclusion are universally quantified, with no selected representative or existential solution.

Further source-convention check: Evans defines U_T=U×(0,T] on printed p. 52, explicitly including the terminal face. Thus “interior” in the initial reconstruction must be read as his parabolic interior, not only the open time cylinder. This endpoint convention was checked separately during comparison and is addressed below rather than silently identifying the two formulations. The displayed regularity symbols C²₁ (Theorem 10) and C² (Theorem 11) were checked on rendered source pages because the extracted text loses subscripts and bars.

Verdict: PASS
The terminal-data theorem matches the note and challenge and does not assume initial equality or an energy estimate. Its disclosed C²₁ regularity generalization is recorded and independently justified by the reflected-pairing proof below. The bounded one-dimensional interval restriction is explicit in the title, Statement and Fidelity section, as required by plan.md section 7.

## Binder and bundle inventory

Each of the twelve fields of each solution bundle has its own row. The quantified variables and domain hypotheses inside the derivative and equation fields are also listed; none is an additional theorem assumed through the bundle.

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ, left endpoint | ruled (plan.md section 7, disclosed bounded-interval restriction) |
| b : ℝ, right endpoint | ruled (plan.md section 7, disclosed bounded-interval restriction) |
| hab : a < b | source |
| T : ℝ | source |
| hT : 0 < T | source |
| Forcing fixed to fun _ _ => 0 | source |
| u : ClassicalSolution a b T 0 | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v : ClassicalSolution a b T 0 | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.value : ℝ → ℝ → ℝ | source |
| u.dx : ℝ → ℝ → ℝ, first spatial derivative witness | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.dxx : ℝ → ℝ → ℝ, second spatial derivative witness | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.dt : ℝ → ℝ → ℝ, time derivative witness | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.cont : ContinuousOn (uncurry u.value) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.dx_cont : ContinuousOn (uncurry u.dx) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.dxx_cont : ContinuousOn (uncurry u.dxx) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.dt_cont : ContinuousOn (uncurry u.dt) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.has_dx : HasDerivAt (u.value t) (u.dx t x) x, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| t : ℝ in u.has_dx | typing |
| ht : t ∈ Icc 0 T in u.has_dx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| x : ℝ in u.has_dx | typing |
| hx : x ∈ Ioo a b in u.has_dx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.has_dxx : HasDerivAt (u.dx t) (u.dxx t x) x, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| t : ℝ in u.has_dxx | typing |
| ht : t ∈ Icc 0 T in u.has_dxx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| x : ℝ in u.has_dxx | typing |
| hx : x ∈ Ioo a b in u.has_dxx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.has_dt : HasDerivAt (fun s => u.value s x) (u.dt t x) t, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| t : ℝ in u.has_dt | typing |
| ht : t ∈ Ioo 0 T in u.has_dt | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| x : ℝ in u.has_dt | typing |
| hx : x ∈ Icc a b in u.has_dt | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| u.equation : u.dt t x − u.dxx t x = 0, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| t : ℝ in u.equation | typing |
| ht : t ∈ Ioo 0 T in u.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| x : ℝ in u.equation | typing |
| hx : x ∈ Ioo a b in u.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| s : ℝ in the time-function lambda of u.has_dt | typing |
| v.value : ℝ → ℝ → ℝ | source |
| v.dx : ℝ → ℝ → ℝ, first spatial derivative witness | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.dxx : ℝ → ℝ → ℝ, second spatial derivative witness | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.dt : ℝ → ℝ → ℝ, time derivative witness | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.cont : ContinuousOn (uncurry v.value) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.dx_cont : ContinuousOn (uncurry v.dx) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.dxx_cont : ContinuousOn (uncurry v.dxx) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.dt_cont : ContinuousOn (uncurry v.dt) (Icc 0 T × Icc a b) | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.has_dx : HasDerivAt (v.value t) (v.dx t x) x, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| t : ℝ in v.has_dx | typing |
| ht : t ∈ Icc 0 T in v.has_dx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| x : ℝ in v.has_dx | typing |
| hx : x ∈ Ioo a b in v.has_dx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.has_dxx : HasDerivAt (v.dx t) (v.dxx t x) x, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| t : ℝ in v.has_dxx | typing |
| ht : t ∈ Icc 0 T in v.has_dxx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| x : ℝ in v.has_dxx | typing |
| hx : x ∈ Ioo a b in v.has_dxx | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.has_dt : HasDerivAt (fun s => v.value s x) (v.dt t x) t, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| t : ℝ in v.has_dt | typing |
| ht : t ∈ Ioo 0 T in v.has_dt | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| x : ℝ in v.has_dt | typing |
| hx : x ∈ Icc a b in v.has_dt | ruled (docs/SPEC_CHANGES.md, 1 December 2026, C²₁ solution class; proof below) |
| v.equation : v.dt t x − v.dxx t x = 0, for the binders immediately below | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| t : ℝ in v.equation | typing |
| ht : t ∈ Ioo 0 T in v.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| x : ℝ in v.equation | typing |
| hx : x ∈ Ioo a b in v.equation | ruled (docs/SPEC_CHANGES.md, 4 December 2026, open-time equation convention) |
| s : ℝ in the time-function lambda of v.has_dt | typing |
| hterminal : ∀ x ∈ Icc a b, u.value T x = v.value T x | source |
| x : ℝ in hterminal | typing |
| hx : x ∈ Icc a b in hterminal | source |
| hboundary : ∀ t ∈ Icc 0 T, u.value t a = v.value t a ∧ u.value t b = v.value t b | source |
| t : ℝ in hboundary | typing |
| ht : t ∈ Icc 0 T in hboundary | source |
| t : ℝ in the conclusion | source |
| ht : t ∈ Icc 0 T in the conclusion | source |
| x : ℝ in the conclusion | source |
| hx : x ∈ Icc a b in the conclusion | source |
| Currying real coordinate functions and uncurry in continuity assertions | typing |

## Source against note; note against Lean

Checked `vault/PDEBase/Parabolic/Heat-Backwards-Uniqueness-Interval.md`, `lean/PDEBase/Parabolic/EnergyUniqueness.lean:457`, `Challenges/PDEBase/Parabolic/EnergyUniqueness.lean:39`, and every field in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40`.

The source permits all bounded C¹-boundary domains in ℝⁿ. Here a<b represents the declared interval restriction, not a claim to the full source theorem. Equal traces of two solutions are equivalent to prescribing a common datum g, and require no separate existence or regularity assumption on g. Continuity makes equality on (a,b) equivalent to equality on [a,b] for the initial or terminal face and extends the final equality to the closed cylinder. Thus the closed-endpoint data do not exclude a source-admissible pair. The conclusion equates values only on the cylinder; it does not incorrectly equate the global functions or entire bundles outside their controlled domain.

Evans's Theorem 11 assumes joint C²; the target only assumes C²₁. This is a genuine strengthening, not merely different notation. The note expressly discloses it, and the owner-selected change is recorded in `docs/SPEC_CHANGES.md` under 1 December 2026. Its proof below uses one time derivative and two spatial derivatives only. The common forcing is identically zero, exactly as in the printed theorem; the formulation does not accidentally assume equality at t=0. Since both derivative witnesses are continuous, the homogeneous PDE on 0<t<T extends by continuity to the relevant closed-cylinder traces, so Evans's terminal-face convention causes no discrepancy in the equation here.

## Independent proof and witness dependence

Let w=u−v. For any 0<S≤T with w(S,·)=0, set P(s)=∫w(s,x)w(S−s,x) dx for 0≤s≤S. Differentiating for 0<s<S and using the homogeneous equations gives

P′(s)=∫[w_xx(s,x)w(S−s,x)−w(s,x)w_xx(S−s,x)] dx.

Integrating each term by parts cancels their interior integrals. Each endpoint product vanishes because w is zero at the spatial endpoints at every time. Only the four continuous derivative fields in the bundle are needed; in particular this does not differentiate w_x in time. Thus P is constant and P(0)=0 by terminal vanishing. At s=S/2 it is the genuine integral ∫w(S/2,x)², hence w(S/2,·)=0 everywhere on the cell. Repeating with S=T/2ⁿ gives zero at a sequence of times tending to zero. Continuity gives w(0,·)=0. Apply the forward energy argument E′=−2∫w_x²≤0 to conclude w=0 on the whole closed cylinder. This proves the stated C²₁ extension independently of the source's stronger regularity and logarithmic-convexity computation. This proves the equality at every point quantified by the target, including the initial and terminal faces.

No constant or solution is existentially quantified in this theorem. The solutions are arbitrary independently supplied bundles satisfying the data hypotheses. Equality holds for every permitted t and x; it is not almost-everywhere equality or equality after choosing a representative. Bounds used to justify integral differentiation may depend on the particular continuous fields and compact cylinder; the conclusion makes no uniform-constant assertion. The proof assumes neither energy monotonicity nor the reflected-pairing identity: both are consequences of the derivative and boundary conditions.

## Definition checks and non-vacuity

Definition body: PASS. All twelve `ClassicalSolution` fields are actual function data, continuity, derivative existence or the PDE. The derivative witnesses are tied to the value by `has_dx`, `has_dxx` and `has_dt`; their uniqueness on the tested slices and continuity fix their traces on the nondegenerate closed rectangle.

Carrier/type: PASS for this theorem's positive T and nondegenerate spatial interval. The structure permits globally defined real functions but controls them only on the stated slices. Values and witnesses outside those slices are not asserted to be derivatives or to solve the PDE. Empty/degenerate cylinders admitted by the bare structure cannot make this theorem vacuous, because its inequalities exclude them.

Representative independence: PASS in the appropriate pointwise sense. These are actual functions, not quotient classes. Changing a value on the controlled domain changes the asserted function; the theorem does not incorrectly treat that as an almost-everywhere equivalence. Changing unconstrained external extensions cannot change equality on the controlled domain. For the periodic case, integer-shift independence of the values follows from the explicit periodicity hypotheses.

Characterization: PASS for the literal C²₁ class stated in the note, with the open-time equation qualification above. It is not asserted to characterize globally C² functions. Any function with the stated partial derivatives can supply these witnesses; no theorem-sized side condition is hidden in the bundle. The 1 December and 4 December specification entries describe precisely these choices.

Arbitrary-choice dependence: PASS. The theorem compares only `value`; it never recovers a solution through `Classical.choose` or a default derivative. Possible arbitrary extensions of derivative witnesses beyond their specified domain have no role in the proof. On the tested domain the derivative links and continuity determine the needed values.

`zeroSolution` at `lean/PDEBase/Parabolic/EnergyUniqueness.lean:88` explicitly fills every field with zero functions, constant-continuity proofs and genuine constant derivative proofs. With u=v it satisfies all the theorem's premises, including either initial or terminal equality. This is an inspected Lean witness, not an assumed inhabitation result. The nonconstant mode exp(−(π/(b−a))²t) sin(π(x−a)/(b−a)) gives a further homogeneous smooth solution. Its denominator is nonzero by a<b. Taking both bundles to represent it satisfies the data hypotheses without making the solution zero.

## Mechanical checks, readability and known traps

`mfg.py coherence` emitted no parameter-free-Prop warning or other semantic warning naming this target. The first run failed on stale generated book and status editions. A later `coherence --upstream` run also reported a stale ledger, and listed the repository-wide backlog of 368 upstream declarations without notes; no displayed example named this target. These diagnostics were not repaired. The whole `ClassicalSolution` structure was inspected: its fields contain no energy inequality, backwards uniqueness axiom or disguised fixed proposition. This report does not claim a new build, axiom check or kernel replay.

The theorem and challenge signatures were compared as text and are identical after whitespace normalization. The challenge imports only Mathlib and the solution specification, not the solution theorem. The prose expands the regularity fields and spells out all domains, so no opaque bundle conceals an added mathematical assumption. The target is actual equality of arbitrary solutions with common data, not a conditional energy identity offered in place of uniqueness.

There is no compact-support claim, dual identification, weak L¹ subsequence assertion, or abstract vector-valued target here. The solutions and energy are real-valued. Derivative existence is expressed by `HasDerivAt`; no totalized `deriv` or `fderiv` can silently turn a nonexistent derivative into zero in the statement. The energy integrals used in the proof have continuous integrands on compact nondegenerate intervals, hence are genuine, finite integrals. Neither a junk integral nor division by zero can supply uniqueness. This comparison is checked with `mfg.py audit-form`; no audit-record command or git write is performed.
