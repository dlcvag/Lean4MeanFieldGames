# Fidelity comparison — Stationary-Torus-Potential-MFG-Saddle-Point-Optimality

## Source premises (written before opening Lean or challenge)

GPV (1.3), local PDF p.9 and pp.10–13: fix smooth V on the standard unit torus, continuous coupling F (potentially nonlocal), and ε≥0; seek u,m and real Hbar, with m≥0 and integral m=1, satisfying the stationary HJB and FP equations. The control convention uses the Legendre expression sup_v(-p·v-L). The source does not state a general convex primal–dual saddle-point theorem. A project sufficient-condition theorem therefore needs its own explicit local convex primitive, Hamiltonian convexity, admissibility, integrability, and complementarity assumptions; it must not be advertised as existence or a converse.

Verdict: PASS

The theorem at `lean/MFG/Potential/ClassicalOptimality.lean:833–906` matches the note's three conclusions and every listed integrability/finiteness restriction. It is an explicitly registered project lemma proving sufficient conditions; it neither constructs a solution nor asserts a converse. GPV only supplies stationary-system context. Its nonlocal couplings are not covered, and the note correctly discloses this. There is no challenge to compare.

Independent proof sketch: write a=-νΔv+H(x,∇v)+μ. The scalar Fenchel inequality gives F(m)+F̃*(a)≥am. With L=H* and Φ(m,w)=mL(-w/m), the Hamiltonian Fenchel inequality gives Φ(m,w)+mH(x,∇v)+w·∇v≥0. Their sum is
F(m)+F̃*(a)+Φ(m,w)+νmΔv+w·∇v-μm≥0.
The assumed FP identity cancels the middle differential terms after integration, and mass one makes the last term -μ. This is weak duality. At the given solution, half-line complementarity gives equality in the scalar inequality, including m=0; w=-m dH(x,∇u) gives equality in the Hamiltonian inequality. Integrating yields zero gap. Applying weak duality first with (m,w) fixed and arbitrary admissible (v,μ), then with (u,lam) fixed and arbitrary admissible (m′,w′), proves both minima. The sign of ν is irrelevant to this cancellation, validating the disclosed generalization to any real ν. No sign or source assumption is silently imported from GPV.

Definitions and hidden fields: inspected `MFG/Spec/Potential/Basic.lean:48–65,85–92`, `AnalysisBase/Spec/Convex/Basic.lean:35`, and `AnalysisBase/Spec/Domains/Torus.lean`. halfLineExtend is F on nonnegative inputs and +∞ otherwise. conjugate is the actual supremum over the continuous dual pairing, not an optimizer-existence axiom. hamiltonianLagrangian is the positive Fenchel conjugate H*, with the velocity sign supplied by -w/m in perspective; the two signs together match the drift -dH. perspective is mL(-w/m) for m>0, zero at (0,0), and +∞ otherwise. The zero-mass branch is a declared constraint, not division by zero. SmoothPeriodic has exactly toFun, smooth, periodic; every field is accounted for in the table. Smooth torus derivatives evaluate periodic Euclidean derivatives at torusSection and are independent of the chosen lattice representative.

Junk-value check: upper finiteness alone would not exclude -∞, so I checked that explicitly. The half-line conjugate is bounded below by the finite value -F(x,0), obtained by testing scalar zero. H* is bounded below by -H(x,0), obtained by testing momentum zero. Thus at m>0 its positive multiple is not -∞, while at m=0 finiteness forces w=0 and perspective=0. At the prescribed flux the supporting gradient makes H* finite; this also proves automatic perspective finiteness for the solution. Consequently all .toReal calls are genuine real values a.e. The possible null exceptional sets do not affect Bochner integrals. All energy terms have explicit integrability premises, and m,w integrability plus bounded smooth periodic derivatives makes every FP term integrable. No classical differentiability is inferred from a zero fderiv.

Nonvacuity: on the unit torus take f(s)=s, F(s)=s²/2, H(p)=|p|²/2, dH(p)=p, u=0, lam=1, m=1. Then w=0, HJB reads 1=1, the constant-density FP equation follows from the zero integral of the periodic Laplacian, F̃*(1)=1/2 and the energies are -1/2 and 1/2. This works for every real ν and all finite dimensions. The conclusion has no existential witnesses or estimate constants: u,lam,m are given, and competitor quantifiers occur after them. In particular the dual comparison only needs FP against the fixed u, exactly as stated in the note.

Readability and scope: the pointwise convexity, differentiability, mass, vacuum condition, and finite-energy hypotheses have standard mathematical meanings. Strict increase is stronger than needed for just weak duality but is an explicitly declared project specialization, not misattributed to GPV. The prose 'right derivative within [0,∞)' should be understood as the relative derivative: it is two-sided at positive s and right-sided at zero, as the Lean and the notation F_s=f require.

Nonblocking provenance corrections: the Lean docstring still cites nonexistent GPV §1.2.4/§4.3.2; the note already disavows those locations. The note's blocking paragraph is also stale: the named definitions now live in MFG/Spec/Potential/Basic.lean. Neither alters this theorem's statement or the verified contextual citation (1.3), but these comments should be updated separately.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | ruled (plan.md section 7, project-lemma ruling) |
| ν : ℝ (any sign) | ruled (plan.md section 7, project-lemma ruling) |
| f : torus → ℝ → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| F : torus → ℝ → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| H : torus → Euclidean space → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| dH : torus → Euclidean space → Euclidean space | ruled (plan.md section 7, project-lemma ruling) |
| m : torus → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| u : SmoothPeriodic d | ruled (plan.md section 7, project-lemma ruling) |
| lam : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hf_mono : for each x, f x strictly increasing on [0,∞) | ruled (plan.md section 7, project-lemma ruling) |
| hF_deriv : for each x and s≥0, derivative of F x within [0,∞) is f x s | ruled (plan.md section 7, project-lemma ruling) |
| hH_conv : for each x, H x convex | ruled (plan.md section 7, project-lemma ruling) |
| hH_diff : for each x,p, derivative of H x equals innerSL(dH x p) | ruled (plan.md section 7, project-lemma ruling) |
| hm_nonneg : m≥0 a.e. | ruled (plan.md section 7, project-lemma ruling) |
| hm_mass : integral m=1 | ruled (plan.md section 7, project-lemma ruling) |
| hHJ_comp : HJB inequality a.e. | ruled (plan.md section 7, project-lemma ruling) |
| hHJ_comp positive-mass implication: equality if 0<m x | ruled (plan.md section 7, project-lemma ruling) |
| hconj_u_fin : half-line conjugate at HJB source less than top a.e. | ruled (plan.md section 7, project-lemma ruling) |
| hfp : integral FP pairing vanishes for every smooth periodic v | ruled (plan.md section 7, project-lemma ruling) |
| hm_int : m integrable | ruled (plan.md section 7, project-lemma ruling) |
| hw_int : -m dH(∇u) integrable | ruled (plan.md section 7, project-lemma ruling) |
| hF_int : F(x,m) integrable | ruled (plan.md section 7, project-lemma ruling) |
| hpersp_int : perspective real part integrable | ruled (plan.md section 7, project-lemma ruling) |
| hconj_u_int : conjugate real part integrable | ruled (plan.md section 7, project-lemma ruling) |
| u.toFun : Euclidean scalar function | ruled (plan.md section 7, project-lemma ruling) |
| u.smooth : C∞ | ruled (plan.md section 7, project-lemma ruling) |
| u.periodic : all integer shifts preserve toFun | ruled (plan.md section 7, project-lemma ruling) |
| primal competitor v : SmoothPeriodic d | ruled (plan.md section 7, project-lemma ruling) |
| primal competitor μ : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| v.toFun : Euclidean scalar function | ruled (plan.md section 7, project-lemma ruling) |
| v.smooth : C∞ | ruled (plan.md section 7, project-lemma ruling) |
| v.periodic : all integer shifts preserve toFun | ruled (plan.md section 7, project-lemma ruling) |
| primal competitor conjugate finiteness a.e. | ruled (plan.md section 7, project-lemma ruling) |
| primal competitor conjugate real-part integrability | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor m′ : torus → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor w′ : torus → Euclidean space | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor m′≥0 a.e. | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor integral m′=1 | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor perspective finite a.e. | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor FP identity tested against fixed u | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor integrability of m′ | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor integrability of w′ | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor integrability of F(x,m′) | ruled (plan.md section 7, project-lemma ruling) |
| dual competitor integrability of perspective real part | ruled (plan.md section 7, project-lemma ruling) |
| spatial evaluation/integration variable x | typing |
| scalar derivative variable s with s≥0 | ruled (plan.md section 7, project-lemma ruling) |
| momentum variable p | typing |
| IsPeriodic lattice shift k | ruled (plan.md section 7, project-lemma ruling) |
| IsPeriodic Euclidean point y | typing |
| hfp test v : SmoothPeriodic d | ruled (plan.md section 7, project-lemma ruling) |
| hfp test v.toFun : Euclidean scalar function | ruled (plan.md section 7, project-lemma ruling) |
| hfp test v.smooth : C∞ | ruled (plan.md section 7, project-lemma ruling) |
| hfp test v.periodic : all integer shifts preserve toFun | ruled (plan.md section 7, project-lemma ruling) |
| coordinate summation index i | typing |

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with two failures: the built book edition and built status edition are out of date. Its five task-status warnings concern FGU/GPSM notes, not this statement; it also reports 422 unnoted upstream declarations globally. It printed no warning about a nullary Prop or this declaration. Those global failures were not repaired because only this comparison may be changed. No build, audit recording, or comparison from another system was used. Inspection of the definitions used here found no hidden nullary proposition assumed as a theorem.

The compact-support, L∞-dual, and L¹ weak-subsequence traps do not enter this argument. Vector-valued operations, if any, use the explicitly identified finite-dimensional Euclidean or normed target, not an unstated completeness/reflexivity assertion.
