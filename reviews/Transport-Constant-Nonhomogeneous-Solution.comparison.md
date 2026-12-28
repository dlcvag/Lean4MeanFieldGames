# Fidelity comparison — Transport-Constant-Nonhomogeneous-Solution

Auditor: codex (OpenAI), 2026-12-03. No other comparison was read.

## Source premises recorded before opening Lean

Source checked in the main checkout at `literature/books/foundations/Evans2010.pdf`; this worktree has no `literature/` directory. The bibliography key was checked against `bibliography/mfgv10_nn.bib`.

Evans §2.1, printed pp. 18–19 (PDF pages 34–35, visually checked): fix a constant vector b∈ℝⁿ. The unknown real function u is defined for every x∈ℝⁿ and t≥0, the PDE is imposed at t>0, and u(x,0)=g(x) for every x. The spatial derivative evaluated on b is b·Dₓu. The characteristic ending at (x,t) is s↦(x+(s−t)b,s), 0≤s≤t. In §2.1.2, equations (4)–(5), the forcing f is given on the half-space. Every sufficiently regular solution has u(x,t)=g(x−tb)+∫₀ᵗ f(x+(s−t)b,s) ds, and the formula solves the equation. Evans derives this formally rather than listing minimal regularity for f. Continuity of f suffices for the characteristic integral in the uniqueness calculation; constructing a C¹ solution requires appropriate spatial differentiability as well as C¹ initial data.

## Binder and hypothesis inventory

Rows cover repeated occurrences in the theorem and challenge, including binders inside the PDE predicate and conclusion. No project-defined bundle occurs in these signatures.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (finite Euclidean dimension) | standing |
| n=0 allowed as a degenerate Euclidean case — ruling: plan.md section 14 | ruled |
| b : EuclideanSpace ℝ (Fin n), fixed constant drift | source |
| g : EuclideanSpace ℝ (Fin n) → ℝ | source |
| hg : ContDiff ℝ 1 g | source |
| f : E → ℝ → ℝ (given forcing) | source |
| hf_cont : ContinuousOn (Function.uncurry f) on t≥0 — ruling: plan.md section 7, restricted statements; docs/SPEC_CHANGES.md, 2 December 2026, transport restatement | ruled |
| Df : E → ℝ → E →L[ℝ] ℝ (spatial derivative field) | typing |
| hf_fderiv : ∀x t, 0≤t → HasFDerivAt (f · t) (Df x t) x — ruling: plan.md section 7, restricted statements; docs/SPEC_CHANGES.md, 2 December 2026, transport restatement | ruled |
| hDf_cont : ContinuousOn (Function.uncurry Df) on t≥0 — ruling: plan.md section 7, restricted statements; docs/SPEC_CHANGES.md, 2 December 2026, transport restatement | ruled |
| x : E in hf_fderiv | source |
| t : ℝ in hf_fderiv | source |
| 0 ≤ t in hf_fderiv | source |
| y : E, spatial derivative variable in hf_fderiv | typing |
| let u : E → ℝ → ℝ := the displayed characteristic formula | source |
| x : E in the initial-value conclusion | source |
| x : E in the PDE (hypothesis for uniqueness, conclusion for existence) | source |
| t : ℝ in that PDE | source |
| 0 < t, restricting the PDE to the interior time half-space | source |
| ut : ℝ, existential time derivative at (x,t) | source |
| Du : E →L[ℝ] ℝ, existential spatial derivative at (x,t) | source |
| HasDerivAt (fun s => u x s) ut t | source |
| HasFDerivAt (fun y => u y t) Du x | source |
| ut + Du b = f x t | source |
| s : ℝ in the time derivative | typing |
| y : E in the spatial derivative | typing |
| p : E × ℝ in the half-space predicate 0≤p.2 | typing |
| s : ℝ, integration variable from 0 to t | source |

## Source against note and note against Lean

I read the note's Statement and Fidelity and compared the public theorem in `lean/PDEBase/FokkerPlanck/TransportConstant.lean` with `Challenges/PDEBase/FokkerPlanck/TransportConstant.lean`. The signatures match (including quantifier order, derivative witnesses, half-space regularity and the characteristic shift). The challenge imports only Mathlib. R5 and the transport entry in `docs/SPEC_CHANGES.md` restore the actual Euclidean setting; there is no remaining arbitrary normed-space binder in the public theorem. Spatial Fréchet derivative evaluation on b equals Evans's gradient dot b.

The note includes n=0. This is harmless under the concrete-Euclidean policy of section 14: E then has a single point, b=0 and every spatial linear functional is zero. The assertion reduces to a constant-in-time solution or the scalar fundamental theorem of calculus; the same characteristic proof applies. Total functions on all real times are a representation convenience: every asserted value and regularity condition concerns t≥0, and full derivatives are required only at t>0. Thus arbitrary values at negative times neither create nor exclude half-space solutions. The PDE is not incorrectly imposed with a two-sided derivative at t=0.

Evans does not state minimal hypotheses for his formal calculation on p. 19. The note explicitly supplies sufficient regularity and states that difference. Those assumptions are therefore classified as a disclosed regularity specification under section 7 rather than silently marked as literal printed hypotheses. The construction theorem covers continuous f with continuous spatial derivative; uniqueness needs only continuous f. No time derivative of f is demanded. The claimed theorem is the classical formula in its stated class, not a theorem for arbitrary rough forcing.

## Independent proof and quantifier dependence

For the homogeneous term the affine map (x,t)↦x−tb is C¹, and composition with g gives Du=Dg(x−tb), ut=−Dg(x−tb)(b). Their sum is zero. For the forcing term write A(x,t)=∫₀ᵗDf(x+(s−t)b,s) ds. Differentiation under the integral on local compact parameter neighborhoods is justified by joint continuity of Df (finite-dimensional Euclidean space). It gives spatial derivative A and time derivative f(x,t)−A(b); no time derivative of f is taken. Continuity of f and Df also gives continuity of these derivatives up to t=0. Their transport sum is f(x,t). This proves both joint C¹ regularity and the actual PDE, not just the integral formula. At zero time the shift vanishes and the zero-length integral is zero, giving the initial condition. The solution is explicitly determined by the data. Derivative witnesses depend on b,g,f,Df,x,t and are the genuine unique derivatives; no uniform constant or unquantified choice is asserted.

## Vacuity, definitions, readability and known traps

Take n=1, b=1, g=0, f=0, Df=0 for satisfiable hypotheses. A nonzero example is g(x)=x on ℝ, giving the homogeneous solution x−t; for f=1 the forced solution is x−t+t=x, whose transport left side is 1. The zero-data example therefore does not hide an empty class.

All derivative equations use HasDerivAt and HasFDerivAt, so a nonexistent derivative cannot be replaced by a junk zero. For t≥0 the forcing integrand is continuous on [0,t], hence genuinely interval-integrable. Negative-time integrals in the total function definition, if any, are not used in any conclusion. No division, quotient representative choice, custom solution predicate or hidden structure field occurs. The hypotheses translate directly into conventional classical PDE language. These targets assert existence/regularity/PDE or uniqueness on the full Euclidean half-space, not a restricted characteristic identity detached from the PDE. The Sobolev support, L∞ duality, vector-valued compactness and L¹ weak-subsequence traps are inapplicable here.

Editorial qualification: the Fidelity prose calls its sufficient regularity hypotheses “sharp.” The theorem proves sufficiency, not necessity. For instance with b=0 and h∈C¹(ℝ) not C², u(x,t)=h(x+t) is C¹ and solves u_t=f(x,t)=h′(x+t), although f need not have a spatial derivative. This does not contradict or weaken the stated theorem, which explicitly assumes Df; the adjective should not be read as an additional necessity claim.

## Mechanical warnings and verification limits

`python3 tools/mfg.py coherence` failed before emitting warnings because the sandbox denied opening the shared `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass that lock. Manual inspection of the four public signatures and their challenge finds no project-defined predicate or structure in the statements and no argument-free project `Prop` assumed as a disguised theorem. The private normed-space proof helpers are not hypotheses of the Euclidean targets. This does not claim an exported-closure coherence run or a fresh compilation. No audit record or git write was made.

Verdict: PASS

The note, public Euclidean theorem and independent challenge agree with the classical source formula in the explicitly stated regularity class. Derivative and integral safeguards are substantive, and all quantifiers have the correct dependence.
