# Fidelity audit: Heat-Backwards-Uniqueness-Torus

## Source premises reconstructed before inspecting Lean

Audit by codex, 4 December 2026. Source: Lawrence C. Evans, *Partial Differential Equations*, second edition (2010), canonical key `evansPartialDifferentialEquations2010`, §2.3.4, printed pp. 62–65 (PDF pages 78–81). Read the local copy at `literature/books/foundations/Evans2010.pdf`; the worktree has no literature directory. Bibliography edition, author and year agree. Inspected the actual page images, including the regularity superscripts. No other comparison or seeded-test fixture was read. A preliminary citation filter also displayed Fidelity excerpts from the notes; the following independent source reconstruction was written before opening the full notes or any Lean, but the stricter instruction to see no note text before reconstruction was therefore not perfectly met.

Evans fixes an arbitrary bounded open U in R^n with C^1 boundary and a terminal time T > 0 (p. 62). Spatial variables x range over U, time over (0,T]; by the standing definition on printed p. 52, U_T = U × (0,T], and Gamma_T is the bottom and lateral boundary, excluding the top. Scalars are real, the Laplacian acts on space, and closures include both time endpoints and the spatial boundary.

Theorem 10 (p. 63) concerns prescribed forcing f and prescribed parabolic boundary values g. Among functions u in C^2_1 of the closed cylinder solving u_t - Delta u = f in U_T and u = g on Gamma_T, there is at most one solution. C^2_1 means continuous u, first and second spatial derivatives, and first time derivative, up to the boundary. For every pair u,v with the same f,g, the conclusion is equality throughout the cylinder, hence its closure by continuity. No second time or mixed derivative is assumed. The printed phrase “There exists only one” is interpreted as uniqueness conditional on solutions, consistently with the heading and proof; no existence proof or compatibility assumptions are supplied here.

Theorem 11 (pp. 63–65) assumes two arbitrary jointly C^2 functions u,v on the closed cylinder, both solving the homogeneous heat equation, with the same lateral data g for every time in [0,T]. It does not assume equality at time zero. Equality u(x,T)=v(x,T) for every x in U implies equality throughout U_T, and then throughout its closure by continuity. There are no existential constants, rates or witnesses in either uniqueness conclusion. Positivity of T and a genuine spatial domain are standing assumptions. The energy calculations are consequences, not premises. No periodic version is printed in this subsection; a torus version requires a separate mathematical justification.

## Verdict

Verdict: PASS — a correctly labelled unprinted one-dimensional periodic analogue, with all assumptions explicit and a direct proof under the stated regularity.

## Binder and bundled-field inventory

Q denotes [0,T]×[0,1]. Every field is listed separately for each solution; its nested coordinate binders and membership hypotheses are included explicitly in that row. Total real-function domains and currying are representation details. There are no hidden typeclass assumptions or additional local bundles.

| Binder or hypothesis | Classification | Explanation / authority |
|---|---|---|
| T : R | source | arbitrary terminal time |
| hT : 0 < T | standing | Evans p. 62; ensures genuine time interval |
| u : ClassicalSolution 0 1 T (fun _ _ => 0) | ruled | plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.value : R → R → R | ruled | the real solution, with time first; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.dx : R → R → R | ruled | witness for the first spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.dxx : R → R → R | ruled | witness for the second spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.dt : R → R → R | ruled | witness for the first time derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.cont : ContinuousOn (uncurry value) Q | ruled | joint continuity of the value; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.dx_cont : ContinuousOn (uncurry dx) Q | ruled | joint continuity of the first spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.dxx_cont : ContinuousOn (uncurry dxx) Q | ruled | joint continuity of the second spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.dt_cont : ContinuousOn (uncurry dt) Q | ruled | joint continuity of the time derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.has_dx : ∀ t ∈ [0,T], ∀ x ∈ (0,1), HasDerivAt (value t) (dx t x) x | ruled | every time slice, every interior spatial point; genuine derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.has_dxx : ∀ t ∈ [0,T], ∀ x ∈ (0,1), HasDerivAt (dx t) (dxx t x) x | ruled | every time slice, every interior spatial point; iterated spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.has_dt : ∀ t ∈ (0,T), ∀ x ∈ [0,1], HasDerivAt (s ↦ value s x) (dt t x) t | ruled | every interior time, every spatial point including endpoints; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| u.equation : ∀ t ∈ (0,T), ∀ x ∈ (0,1), dt t x - dxx t x = 0 | ruled | project-lemma decision of 22 November 2026 in plan.md section 7; periodic setting in section 14 |
| v : ClassicalSolution 0 1 T (fun _ _ => 0) | ruled | plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.value : R → R → R | ruled | the real solution, with time first; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.dx : R → R → R | ruled | witness for the first spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.dxx : R → R → R | ruled | witness for the second spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.dt : R → R → R | ruled | witness for the first time derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.cont : ContinuousOn (uncurry value) Q | ruled | joint continuity of the value; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.dx_cont : ContinuousOn (uncurry dx) Q | ruled | joint continuity of the first spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.dxx_cont : ContinuousOn (uncurry dxx) Q | ruled | joint continuity of the second spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.dt_cont : ContinuousOn (uncurry dt) Q | ruled | joint continuity of the time derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.has_dx : ∀ t ∈ [0,T], ∀ x ∈ (0,1), HasDerivAt (value t) (dx t x) x | ruled | every time slice, every interior spatial point; genuine derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.has_dxx : ∀ t ∈ [0,T], ∀ x ∈ (0,1), HasDerivAt (dx t) (dxx t x) x | ruled | every time slice, every interior spatial point; iterated spatial derivative; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.has_dt : ∀ t ∈ (0,T), ∀ x ∈ [0,1], HasDerivAt (s ↦ value s x) (dt t x) t | ruled | every interior time, every spatial point including endpoints; plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| v.equation : ∀ t ∈ (0,T), ∀ x ∈ (0,1), dt t x - dxx t x = 0 | ruled | project-lemma decision of 22 November 2026 in plan.md section 7; periodic setting in section 14 |
| hu : ∀ t ∈ [0,T], Periodic (u.value t) 1 ∧ Periodic (u.dx t) 1 | ruled | project-lemma decision of 22 November 2026, plan.md section 7; periodic setting section 14. Each Periodic quantifies over every real x and asserts h(x+1)=h(x) |
| hv : ∀ t ∈ [0,T], Periodic (v.value t) 1 ∧ Periodic (v.dx t) 1 | ruled | project-lemma decision of 22 November 2026, plan.md section 7; periodic setting section 14. Each Periodic quantifies over every real x and asserts h(x+1)=h(x) |
| hterminal : ∀ x ∈ [0,1], u.value T x = v.value T x | ruled | plan.md section 7, project-lemma decision of 22 November 2026; explicit periodic setting in section 14 |
| conclusion t : R | source | every time |
| conclusion ht : t ∈ [0,T] | source | full closed time interval, including 0 and T |
| conclusion x : R | ruled | plan.md section 14: every real representative of the unit torus |

## Source against note; note against Lean

The title and Statement specify the one-dimensional unit torus. The Fidelity section and `project-lemma` tag expressly say this is not printed in Evans. This satisfies the 22 November project-lemma decision, subject to the independent proof below. The replacement of lateral boundary data by periodic values and first derivatives is substantive and is disclosed. The Statement also carefully describes a cellwise class: it does not require f to be globally periodic or dxx to match across the seam. Thus it covers smooth torus solutions and also more general cellwise solutions. It should not be read as identifying every admissible bundle with a globally C² periodic lift. For example, a periodic extension of x²(1-x)³ on [0,1] has matching values and first derivatives but second derivatives 2 and 0 at the seam; with induced cellwise forcing it lies in the forward theorem class. The explicit cellwise Statement remains correct.

The source uses joint C²; the note explicitly uses C²₁ and says this is a larger class. The 1 December 2026 `docs/SPEC_CHANGES.md` entry records that change. The proof below checks it independently: no second time derivative or mixed derivative is needed. Equality at the terminal face, not at time zero, is assumed. The terminal equality on the closed spatial cell is equivalent to interior equality by continuity. For homogeneous forcing, equality dt=dxx extends from the open cylinder to its closure by continuity, so omitting the PDE at t=T creates no additional freedom.

The signatures in `lean/PDEBase/Parabolic/EnergyUniquenessTorus.lean` were inspected directly, including the Spec definition. Each has exactly the fields, data, and closed time interval printed in the Statement. The conclusion is equality of values at every real spatial representative, not bundle equality, an almost-everywhere assertion, or an assumed energy identity. No hypothesis supplies the conclusion in disguise.

## Independent proof and dependence of conclusions

Let w=u-v. Its value and derivative witnesses have the required continuity and genuine derivative identities, and w_t=w_xx on the open cylinder. Periodicity gives w(s,1)=w(s,0) and w_x(r,1)=w_x(r,0) for any s,r in [0,T], so all bilinear boundary terms cancel. Continuous functions on the compact cell are integrable, and the continuous time derivative supplies a uniform dominating bound for differentiating their products under the integral. Integration by parts needs exactly the two linked spatial derivative fields. Hence E(t)=∫w(t,x)² dx is continuous on [0,T] and has E′(t)=-2∫w_x(t,x)² dx≤0 for 0<t<T. To recover initial vanishing from terminal vanishing, for any S in (0,T] with w(S,·)=0 define P_S(s)=∫w(s,x)w(S-s,x) dx. On 0<s<S, P_S′ is ∫(w_xx(s)w(S-s)-w(s)w_xx(S-s)) dx=0 by integration by parts and the boundary cancellation already verified. Continuity extends constancy to [0,S]. Then P_S(0)=0 and P_S(S/2)=E(S/2), giving w(S/2,·)=0 by continuity and positivity of squared integrals on a positive-length interval. Repeating with S=T/2^n and taking n→∞ gives w(0,·)=0. Since E(0)=0, nonnegativity and monotonicity force E=0 on [0,T]; spatial continuity then forces w=0 at every cell point, including endpoints. Every real x is an integer translate of a point of [0,1), so periodicity extends the equality to every representative. This proves the actual target without additional differentiability, energy, integrability or compatibility premises.

There are no existential constants or witnesses in the conclusion. Equality is uniform in all the input solutions and data, with universally quantified t and x in the stated ranges. Bounds from compactness may depend on the two input functions, the spatial interval and T inside the proof only; no output constant is permitted to depend on an unquantified parameter. This matches the uniqueness content of the source.

## Definition, vacuity, junk-value and readability checks

For this theorem the spatial cell has positive length and hT gives T>0. Thus the degeneracy found in the separate definition audit is excluded. In this setting the bundle body and carrier have the intended C²₁ meaning: derivative uniqueness determines the witnesses on the interior and continuity determines their boundary traces. Ambient values outside the checked cylinder are merely extensions, not asserted PDE data. There is no quotient-dependent choice; periodicity of values ensures representative-independent equality on R/Z. The dx periodicity explicitly supplies the seam matching needed in integration by parts; matching dxx is not needed for this cellwise project lemma. No `Classical.choose` or arbitrary default supplies a derivative. The `HasDerivAt` fields require actual derivatives at each tested point; the proof obtains any `deriv` identity from those fields. The headline contains neither integrals nor division. The auxiliary integrals are genuine finite integrals of continuous functions on compact intervals, and all halving denominators are nonzero numerical constants.

Nonvacuity: the inspected `zeroSolution` sets all four functions to zero and proves each field by continuity and `hasDerivAt_const`. Taking u=v equal to it satisfies every theorem premise with T=1. More informative nonzero witnesses are exp(-4π²t) cos(2πx), with their actual derivatives and zero forcing, taking u=v. The derivative fields and datum equalities are satisfiable; the conclusion is substantive for arbitrary pairs, not just these witnesses.

The assumptions are standard scalar classical PDE conditions. The target establishes full uniqueness backwards from terminal data, not a helper estimate masquerading as uniqueness or an existence assertion. The named known traps about compact support on restricted measures, L-infinity duality, vector-valued target geometry and weak compactness of L1-bounded sets do not enter this statement or argument. No misleading source misprint was newly established; the reading of Theorem 10 as at-most-one is supported by its proof.

## Source convention checked additionally

Evans Appendix A.3, printed p. 702 (PDF page 711), was also inspected as an image: derivatives on the open domain extend continuously to its closure, and the anisotropic class uses u, D_x u, D_x²u and u_t. This supports one-sided boundary traces on a nondegenerate cylinder; it does not require arbitrary ambient extensions to be differentiable across the outer boundary. The definitions of U_T and its parabolic boundary on p. 52 include the top in U_T.

## Mechanical warnings and scope of verification

The existing export's `.lake/build/lean4mfg/inputs.sha` matches `project.input_hash` for the current worktree. All requested declarations are present in `production.json`. Ran the exact `coherence.disguised_theorems` warning routine used by `mfg.py coherence` against these five notes and their current exported closures: **no warnings**. Every local closure entry has `prop: false`; there is no nullary proposition assumed as a hidden theorem. This was a targeted warning check, not a full coherence run (which also loads review records and takes a writable shared memory lock). No rebuild, audit-recording command, approval command or writing git command was run. The mathematical arguments and source files were inspected; this report does not claim a fresh kernel replay or challenge check. No challenge exists for these targets.
