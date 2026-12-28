# Fidelity audit: Heat-Energy-Uniqueness-Interval

## Source premises reconstructed before inspecting Lean

Audit by codex, 4 December 2026. Source: Lawrence C. Evans, *Partial Differential Equations*, second edition (2010), canonical key `evansPartialDifferentialEquations2010`, §2.3.4, printed pp. 62–65 (PDF pages 78–81). Read the local copy at `literature/books/foundations/Evans2010.pdf`; the worktree has no literature directory. Bibliography edition, author and year agree. Inspected the actual page images, including the regularity superscripts. No other comparison or seeded-test fixture was read. A preliminary citation filter also displayed Fidelity excerpts from the notes; the following independent source reconstruction was written before opening the full notes or any Lean, but the stricter instruction to see no note text before reconstruction was therefore not perfectly met.

Evans fixes an arbitrary bounded open U in R^n with C^1 boundary and a terminal time T > 0 (p. 62). Spatial variables x range over U, time over (0,T]; by the standing definition on printed p. 52, U_T = U × (0,T], and Gamma_T is the bottom and lateral boundary, excluding the top. Scalars are real, the Laplacian acts on space, and closures include both time endpoints and the spatial boundary.

Theorem 10 (p. 63) concerns prescribed forcing f and prescribed parabolic boundary values g. Among functions u in C^2_1 of the closed cylinder solving u_t - Delta u = f in U_T and u = g on Gamma_T, there is at most one solution. C^2_1 means continuous u, first and second spatial derivatives, and first time derivative, up to the boundary. For every pair u,v with the same f,g, the conclusion is equality throughout the cylinder, hence its closure by continuity. No second time or mixed derivative is assumed. The printed phrase “There exists only one” is interpreted as uniqueness conditional on solutions, consistently with the heading and proof; no existence proof or compatibility assumptions are supplied here.

Theorem 11 (pp. 63–65) assumes two arbitrary jointly C^2 functions u,v on the closed cylinder, both solving the homogeneous heat equation, with the same lateral data g for every time in [0,T]. It does not assume equality at time zero. Equality u(x,T)=v(x,T) for every x in U implies equality throughout U_T, and then throughout its closure by continuity. There are no existential constants, rates or witnesses in either uniqueness conclusion. Positivity of T and a genuine spatial domain are standing assumptions. The energy calculations are consequences, not premises. No periodic version is printed in this subsection; a torus version requires a separate mathematical justification.

## Verdict

Verdict: PASS — the disclosed interval uniqueness theorem is true and its full pointwise conclusion agrees with Lean.

## Binder and bundled-field inventory

Q denotes [0,T]×[a,b]. Every field is listed separately for each solution; its nested coordinate binders and membership hypotheses are included explicitly in that row. Total real-function domains and currying are representation details. There are no hidden typeclass assumptions or additional local bundles.

| Binder or hypothesis | Classification | Explanation / authority |
|---|---|---|
| a : R | ruled | interval restriction; plan.md section 14 and restricted-case decision of 22 November 2026, section 7 |
| b : R | ruled | plan.md section 14; same disclosed interval restriction |
| hab : a < b | standing | a nonempty interval is the explicit one-dimensional domain |
| T : R | source | arbitrary terminal time |
| hT : 0 < T | standing | Evans p. 62; ensures genuine time interval |
| f : R → R → R | source | same arbitrary forcing for both functions; only its values on the open cylinder enter |
| u : ClassicalSolution a b T f | source | Evans Theorem 10, C²₁ regularity |
| u.value : R → R → R | source | the real solution, with time first; Evans Theorem 10, C²₁ regularity |
| u.dx : R → R → R | source | witness for the first spatial derivative; Evans Theorem 10, C²₁ regularity |
| u.dxx : R → R → R | source | witness for the second spatial derivative; Evans Theorem 10, C²₁ regularity |
| u.dt : R → R → R | source | witness for the first time derivative; Evans Theorem 10, C²₁ regularity |
| u.cont : ContinuousOn (uncurry value) Q | source | joint continuity of the value; Evans Theorem 10, C²₁ regularity |
| u.dx_cont : ContinuousOn (uncurry dx) Q | source | joint continuity of the first spatial derivative; Evans Theorem 10, C²₁ regularity |
| u.dxx_cont : ContinuousOn (uncurry dxx) Q | source | joint continuity of the second spatial derivative; Evans Theorem 10, C²₁ regularity |
| u.dt_cont : ContinuousOn (uncurry dt) Q | source | joint continuity of the time derivative; Evans Theorem 10, C²₁ regularity |
| u.has_dx : ∀ t ∈ [0,T], ∀ x ∈ (a,b), HasDerivAt (value t) (dx t x) x | source | every time slice, every interior spatial point; genuine derivative; Evans Theorem 10, C²₁ regularity |
| u.has_dxx : ∀ t ∈ [0,T], ∀ x ∈ (a,b), HasDerivAt (dx t) (dxx t x) x | source | every time slice, every interior spatial point; iterated spatial derivative; Evans Theorem 10, C²₁ regularity |
| u.has_dt : ∀ t ∈ (0,T), ∀ x ∈ [a,b], HasDerivAt (s ↦ value s x) (dt t x) t | source | every interior time, every spatial point including endpoints; Evans Theorem 10, C²₁ regularity |
| u.equation : ∀ t ∈ (0,T), ∀ x ∈ (a,b), dt t x - dxx t x = f t x | ruled | plan.md section 14; open-time generalization justified below without any condition on f(T,x) |
| v : ClassicalSolution a b T f | source | Evans Theorem 10, C²₁ regularity |
| v.value : R → R → R | source | the real solution, with time first; Evans Theorem 10, C²₁ regularity |
| v.dx : R → R → R | source | witness for the first spatial derivative; Evans Theorem 10, C²₁ regularity |
| v.dxx : R → R → R | source | witness for the second spatial derivative; Evans Theorem 10, C²₁ regularity |
| v.dt : R → R → R | source | witness for the first time derivative; Evans Theorem 10, C²₁ regularity |
| v.cont : ContinuousOn (uncurry value) Q | source | joint continuity of the value; Evans Theorem 10, C²₁ regularity |
| v.dx_cont : ContinuousOn (uncurry dx) Q | source | joint continuity of the first spatial derivative; Evans Theorem 10, C²₁ regularity |
| v.dxx_cont : ContinuousOn (uncurry dxx) Q | source | joint continuity of the second spatial derivative; Evans Theorem 10, C²₁ regularity |
| v.dt_cont : ContinuousOn (uncurry dt) Q | source | joint continuity of the time derivative; Evans Theorem 10, C²₁ regularity |
| v.has_dx : ∀ t ∈ [0,T], ∀ x ∈ (a,b), HasDerivAt (value t) (dx t x) x | source | every time slice, every interior spatial point; genuine derivative; Evans Theorem 10, C²₁ regularity |
| v.has_dxx : ∀ t ∈ [0,T], ∀ x ∈ (a,b), HasDerivAt (dx t) (dxx t x) x | source | every time slice, every interior spatial point; iterated spatial derivative; Evans Theorem 10, C²₁ regularity |
| v.has_dt : ∀ t ∈ (0,T), ∀ x ∈ [a,b], HasDerivAt (s ↦ value s x) (dt t x) t | source | every interior time, every spatial point including endpoints; Evans Theorem 10, C²₁ regularity |
| v.equation : ∀ t ∈ (0,T), ∀ x ∈ (a,b), dt t x - dxx t x = f t x | ruled | plan.md section 14; open-time generalization justified below without any condition on f(T,x) |
| hinitial : ∀ x ∈ [a,b], u.value 0 x = v.value 0 x | source | common initial data; closure equivalent by continuity |
| hboundary : ∀ t ∈ [0,T], u.value t a = v.value t a ∧ u.value t b = v.value t b | source | same lateral datum at both endpoints; no derivative boundary conditions |
| conclusion t : R | source | every time |
| conclusion ht : t ∈ [0,T] | source | full closed time interval, including 0 and T |
| conclusion x : R | source | every spatial point |
| conclusion hx : x ∈ [a,b] | source | interior equality extends to boundary by continuity |

## Source against note; note against Lean

The title and Statement name the bounded interval restriction, and Fidelity says the source treats arbitrary bounded C¹ domains in R^n. This is an allowed restricted case under plan.md section 7, not full coverage of the multidimensional result. Taking two solutions with common traces is equivalent to assigning a common boundary function: define that function from either trace. There is no extra boundary compatibility assumption hidden in the bundle.

The real forcing is shared exactly, so subtraction gives a homogeneous equation without any regularity assumption on a separately supplied f. There is a small source-domain distinction: Evans U_T includes t=T, whereas the note and bundle impose the forced PDE only for 0<t<T. With arbitrary f, its top values need not agree with the continuous derivative trace: the zero solution with f=0 below T and f(T,x)=1 demonstrates this. This is a valid strengthening of uniqueness, not an equivalent formulation of the full source PDE at the top. The Statement gives the bounds explicitly; the independent proof below justifies the generalization under plan.md section 14. No endpoint of the equality conclusion is lost.

The signatures in `lean/PDEBase/Parabolic/EnergyUniqueness.lean` were inspected directly, including the Spec definition. Each has exactly the fields, data, and closed time interval printed in the Statement. The conclusion is equality of values at every point of the closed spatial interval, not bundle equality, an almost-everywhere assertion, or an assumed energy identity. No hypothesis supplies the conclusion in disguise.

## Independent proof and dependence of conclusions

Let w=u-v. Its value and derivative witnesses have the required continuity and genuine derivative identities, and w_t=w_xx on the open cylinder. Common lateral traces give w(s,a)=w(s,b)=0 for every s in [0,T], so all bilinear boundary terms vanish. Continuous functions on the compact cell are integrable, and the continuous time derivative supplies a uniform dominating bound for differentiating their products under the integral. Integration by parts needs exactly the two linked spatial derivative fields. Hence E(t)=∫w(t,x)² dx is continuous on [0,T] and has E′(t)=-2∫w_x(t,x)² dx≤0 for 0<t<T. Since E(0)=0, nonnegativity and monotonicity force E=0 on [0,T]; spatial continuity then forces w=0 at every cell point, including endpoints. This proves the actual target without additional differentiability, energy, integrability or compatibility premises.

There are no existential constants or witnesses in the conclusion. Equality is uniform in all the input solutions and data, with universally quantified t and x in the stated ranges. Bounds from compactness may depend on the two input functions, the spatial interval and T inside the proof only; no output constant is permitted to depend on an unquantified parameter. This matches the uniqueness content of the source.

## Definition, vacuity, junk-value and readability checks

For this theorem the spatial cell has positive length and hT gives T>0. Thus the degeneracy found in the separate definition audit is excluded. In this setting the bundle body and carrier have the intended C²₁ meaning: derivative uniqueness determines the witnesses on the interior and continuity determines their boundary traces. Ambient values outside the checked cylinder are merely extensions, not asserted PDE data. There is no quotient-dependent choice; the conclusion concerns restrictions of value to the cylinder and is independent of all off-cylinder extensions. No `Classical.choose` or arbitrary default supplies a derivative. The `HasDerivAt` fields require actual derivatives at each tested point; the proof obtains any `deriv` identity from those fields. The headline contains neither integrals nor division. The auxiliary integrals are genuine finite integrals of continuous functions on compact intervals, and all halving denominators are nonzero numerical constants.

Nonvacuity: the inspected `zeroSolution` sets all four functions to zero and proves each field by continuity and `hasDerivAt_const`. Taking u=v equal to it satisfies every theorem premise with T=1 and a=0,b=1. More informative nonzero witnesses are exp(-(π/(b-a))²t) sin(π(x-a)/(b-a)), with their actual derivatives and zero forcing, taking u=v. The derivative fields and datum equalities are satisfiable; the conclusion is substantive for arbitrary pairs, not just these witnesses.

The assumptions are standard scalar classical PDE conditions. The target establishes full uniqueness from initial data, not a helper estimate masquerading as uniqueness or an existence assertion. The named known traps about compact support on restricted measures, L-infinity duality, vector-valued target geometry and weak compactness of L1-bounded sets do not enter this statement or argument. No misleading source misprint was newly established; the reading of Theorem 10 as at-most-one is supported by its proof.

## Source convention checked additionally

Evans Appendix A.3, printed p. 702 (PDF page 711), was also inspected as an image: derivatives on the open domain extend continuously to its closure, and the anisotropic class uses u, D_x u, D_x²u and u_t. This supports one-sided boundary traces on a nondegenerate cylinder; it does not require arbitrary ambient extensions to be differentiable across the outer boundary. The definitions of U_T and its parabolic boundary on p. 52 include the top in U_T.

## Mechanical warnings and scope of verification

The existing export's `.lake/build/lean4mfg/inputs.sha` matches `project.input_hash` for the current worktree. All requested declarations are present in `production.json`. Ran the exact `coherence.disguised_theorems` warning routine used by `mfg.py coherence` against these five notes and their current exported closures: **no warnings**. Every local closure entry has `prop: false`; there is no nullary proposition assumed as a hidden theorem. This was a targeted warning check, not a full coherence run (which also loads review records and takes a writable shared memory lock). No rebuild, audit-recording command, approval command or writing git command was run. The mathematical arguments and source files were inspected; this report does not claim a fresh kernel replay or challenge check. No challenge exists for these targets.
