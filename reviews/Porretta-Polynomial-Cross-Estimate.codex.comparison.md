# Fidelity comparison: Porretta-Polynomial-Cross-Estimate

Auditor: codex (OpenAI). Date: 2026-12-05.

## Source premises and quantifiers (recorded before opening Lean)

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, printed pp. 61 and 68–69, equations (6.2)–(6.3), Corollary 6.16. Fix a periodic d-dimensional torus and T>0. The chapter works with smooth classical solutions, strictly positive density m and initial density m0 of mass one. Set viscosity to 1 and potential to zero. The system is -u_t-Δu+|Du|²/2=F(m), m_t-Δm-div(mDu)=0, with m(0)=m0 and u(T)=uT. F is smooth on positive densities, nonnegative and nondecreasing on its nonnegative-density domain. Assume m0 is C¹, m0≥κ0>0, uT is C² and uT≥1. For every real r≥1 the estimate bounds the sum of the integrals of mF(m)u^(r-1) and u^(r-1)|Du|²(m+m0) by C times the integral of u^(r-1), plus c_r. Constants are chosen uniformly over solutions; the printed dependence is only r,F,||m0||C¹,||uT||C² (the domain and horizon are fixed). No arbitrary bound chosen after a solution is the intended estimate.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Fixed torus dimension; zero-dimensional extension discussed below. |
| `T : ℝ` | source | Time horizon. |
| `κ₀ : ℝ` | source | Positive lower bound on initial density. |
| `M₁ : ℝ` | source | Numerical bound for the source's C¹ norm of m0. |
| `M₂ : ℝ` | source | Numerical bound for the source's C² norm of uT. |
| `hT : 0 < T` | source | Positive horizon. |
| `hκ₀ : 0 < κ₀` | source | Strict lower bound. |
| `F : ℝ → ℝ` | typing | Total real extension of density coupling; only nonnegative arguments enter the estimate. |
| `hF_mono : Monotone F` | ruled (plan.md section 7, Restricted statements and project lemmas) | Global monotonicity restricts the allowable total extensions; explicitly stated and disclosed. |
| `hF_nonneg`, including `z : ℝ` and `0 ≤ z` | source | Nonnegativity for every nonnegative density. |
| Existential `C : ℝ`, `0 < C` | source | Leading positive bound; its stronger uniformity in r is justified below. |
| Universal `r : ℝ` | source | Arbitrary finite real exponent. |
| `1 ≤ r` | source | Includes r=1. |
| Existential `c_r : ℝ`, `0 < c_r` | source | Additive bound for each r. |
| `u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | source | Value function, with total time extension. |
| `m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` | source | Density, with total time extension. |
| `m₀ : EuclideanSpace ℝ (Fin d) → ℝ` | source | Initial data. |
| `u_T : EuclideanSpace ℝ (Fin d) → ℝ` | source | Terminal data. |
| `ContDiff ℝ ∞ (Function.uncurry u)` | ruled (plan.md section 7, Restricted statements and project lemmas) | Globally smooth representative, explicitly named in Statement and Fidelity; source uses smooth solutions on the cylinder. |
| `ContDiff ℝ ∞ (Function.uncurry m)` | ruled (plan.md section 7, Restricted statements and project lemmas) | Same smooth representative restriction. |
| Periodicity of every spatial slice of u on `[0,T]` | standing | Torus model. |
| Periodicity of every spatial slice of m on `[0,T]` | standing | Torus model. |
| `∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x` | source | Nonnegative density; strict positivity follows from the smooth parabolic flow and positive initial density. |
| `∀ x, m 0 x = m₀ x` | source | Initial condition. |
| `∀ x, u T x = u_T x` | source | Terminal condition. |
| Cell integral of m0 equals 1 | standing | Probability normalization. |
| `∀ x, κ₀ ≤ m₀ x` | source | Uniform positive lower bound. |
| `∀ x, ‖m₀ x‖ ≤ M₁` | source | Zeroth-order C¹ bound. |
| `∀ i x, ‖partialDeriv i m₀ x‖ ≤ M₁` | source | First-order C¹ bound. |
| `∀ x, 1 ≤ u_T x` | source | Terminal lower bound. |
| `∀ x, ‖u_T x‖ ≤ M₂` | source | Zeroth-order C² bound. |
| `∀ i x, ‖partialDeriv i u_T x‖ ≤ M₂` | source | First-order C² bound. |
| `∀ i j x, ‖partialDeriv i (partialDeriv j u_T) x‖ ≤ M₂` | source | Second-order C² bound. |
| Hamilton–Jacobi equality at every `(t,x)` in the cylinder | source | Viscosity 1, potential 0, quadratic kinetic term. |
| Fokker–Planck equality at every `(t,x)` in the cylinder | source | Sign and divergence as in (6.2). |
| Repeated `t : ℝ`, `t ∈ Icc 0 T` | source | Time quantifiers in the hypotheses. |
| Repeated `x : EuclideanSpace ℝ (Fin d)` | source | Spatial point quantifiers, including integration. |
| `i : Fin d` | typing | Coordinate index for partial derivatives and sums. |
| `j : Fin d` | typing | Second coordinate index. |
| Bound variables `s : ℝ`, `y : EuclideanSpace ℝ (Fin d)` | typing | Variables differentiated in the PDE expressions. |
| `IsPeriodic` expansion: every integer vector `k : Fin d → ℤ` and every `x`, translation equality | standing | Exactly lattice periodicity, no hidden analytic premise. |
| `euclideanCell` expansion: each coordinate `i` lies in `(0,1]` | typing | Unit-volume fundamental domain. |
| `partialDeriv` expansion: `fderiv ℝ f x (EuclideanSpace.single i 1)` | typing | Classical coordinate differential, genuine under smoothness. |

No `SmoothPeriodic` bundle is used by this statement: its toFun/smooth/periodic fields are not hidden premises. The target uses the unbundled periodicity predicate inspected in `lean/AnalysisBase/Spec/Domains/Torus.lean:27`.

## Source against note; note against Lean

The note's Statement explicitly says F is nondecreasing on all of ℝ; Fidelity explicitly says this is a restricted case, gives F(z)=z² as an excluded total extension, and disclaims full source coverage. This meets the section 7 restriction rule. No suppressed extension is being silently treated as the same input. The same sections explicitly describe global smooth representatives. The PDE signs, terminal versus initial conditions, cell, exponent r−1, both summands, m+m0 weight, and derivative norm bounds match the source and note.

The declaration at `lean/MFG/Weak/CrossEstimates.lean:1735` and challenge at `Challenges/MFG/Weak/CrossEstimates.lean:108` have the same signature and quantifier order. I compared their actual text, not just the note's generated signature. The theorem is the estimate, not an assumption of that estimate. The auxiliary identities are not substituted for the target.

## Constants and independent proof check

C may depend on d,T,κ0,M1,M2,F, but not on r or the solution/data within those bounds. c_r may additionally depend on r. The book's corollary lists r among dependencies, but its final displayed bound on p. 69 separates an r-dependent additive energy term from C(F,||m0||C¹,||uT||C²). Thus the stronger leading-constant uniformity is supported by the proof, not by misreading the corollary's prose.

Proof sketch: the backward minimum principle gives u≥1. Integrate the polynomial cross identity with φ(u)=u^r, ψ(m)=m. Bound m0 F(m) by half of mF(m) plus M F(2M), where M=max(0,M1). Weighted Young's inequality bounds the Dm0 term using d M²/κ0. Split u at max(1,8(r−1)) to absorb the part of (r−1)u^(r−2)|Du|² at large u; its remaining coefficient is bounded by K_r=(r−1)max(1,8(r−1))^|r−2|. Mass preservation bounds the terminal contribution by a multiple of max(1,M2)^r. At r=1, K_r=0, giving a uniform bound on the unweighted gradient cross energy. Substituting this base estimate at general r gives the desired estimate with a uniform leading coefficient. For example the implementation chooses A=4(M F(2M)+2d M²/κ0), B=A T+4 max(1,M2), C=A+1, and c_r=4K_r B+4 max(1,M2)^r. These choices respect all dependence restrictions and are positive as required. No bound depends on an individual solution.

Dropping global smoothness of F is harmless here: the equation identifies F(m) with a continuous differential expression on the cylinder; the argument differentiates u and m, not F. Allowing m≥0 does not open a vacuum loophole: the linear smooth Fokker–Planck equation with positive m0 preserves positivity on a compact cylinder. For d=0 the cell is a singleton of mass one, the gradient sums vanish, and the equations reduce to m=1 and -u'=F(1); the estimate remains elementary. The concrete periodic representation agrees with the setting allowed in plan.md section 14.

## Vacuity, junk values, readability and traps

Take F=0, m=m0=1, u=uT=1, 0<κ0≤1 and M1,M2≥1: every hypothesis is satisfied. Arbitrary impossible numerical bounds may yield an empty data class, but this does not make the whole estimate vacuous. Smoothness makes every fderiv and deriv genuine, including the data derivatives obtained by restriction to initial/terminal slices. The minimum principle prevents zero/negative-base real-power artifacts. All integrands are continuous on a compact cell closure and time interval; in particular F(m) is continuous by the PDE even if F was not assumed continuous. Thus the integrals are actual finite integrals, not zero fallbacks. The only division in the statement is by 2. Boundary changes from closed to half-open cells and time intervals are null sets. There is no infinite exponent r=∞ to omit: the expression u^(r−1) is a finite-power estimate, not an Lp norm formulation admitting ∞ by substitution.

The hypotheses have ordinary PDE meanings and no unnecessary abstract carrier. There is no compact-support/density argument, identification of the dual of L∞, unqualified vector integration, or L¹ weak subsequence claim.

Verdict: PASS — faithful, explicitly restricted polynomial cross-estimate, with correct uniform quantifiers and nonvacuous analytic operations.

## Mechanical warnings and audit scope

Ran `python3 tools/mfg.py coherence` without `--write`. It reported stale built book and status editions, plus open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters, and 422 upstream declarations without notes. None was a warning on this target; no argument-free Prop warning was printed for it. I also inspected the definitions used by the target, rather than treating absence of a warning as a proof of fidelity. The unrelated generated editions were not rebuilt. This is a statement audit, not a fresh kernel replay. No other system's comparison or audit fixture was read. No audit record was written.

