# Fidelity comparison: Heat-Cauchy-Maximum-Principle

Auditor: codex. Source: `literature/books/foundations/Evans2010.pdf`, Evans, *Partial Differential Equations*, second edition (2010). The cited source pages and Appendix A conventions were inspected before the Lean/challenges. Citation-locating excerpts from the notes were seen first; the premises below were written before examining their complete statements. No other comparison was consulted.

## Source premises recorded first

Evans §2.3.3, Theorem 6, printed pp. 57–58 (PDF pp. 73–74): fix a positive integer dimension n and T>0. For every real-valued u on R^n×[0,T] of class C^{2,1} on R^n×(0,T] and continuous on the closed strip, assume u_t−Δu=0 in R^n×(0,T), u(x,0)=g(x), and there are constants A,a>0, uniform in x and t, with u(x,t)≤A exp(a|x|²) for all x and 0≤t≤T. Then the supremum of u on the closed strip equals the supremum of g on R^n, allowing +∞. There is no boundedness assumption on g. Appendix A.3, p.702, defines C^{2,1} through joint continuity of u,D_xu,D_x²u,u_t up to the top.

Verdict: PASS

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `hn : 0 < n` | standing | Evans uses positive dimension. |
| `T : ℝ` | source | Arbitrary terminal time. |
| `hT : 0 < T` | source | The strip has positive duration. |
| `u` | source | Arbitrary candidate solution; the total extension beyond [0,T] is immaterial. |
| `g` | source | Arbitrary initial datum. |
| `hux` | source | Spatial C² slices, for every time in (0,T]. |
| `hut` | source | Temporal C¹ slices, for every spatial point. |
| `hux_cont` | source | Every first coordinate derivative is jointly continuous, i∈Fin n. |
| `huxx_cont` | source | Every second coordinate derivative is jointly continuous, i,j∈Fin n. |
| `hut_cont` | source | The within-(0,T] time derivative is jointly continuous. |
| `huc` | source | The solution is continuous on the closed strip/cylinder. |
| `hpde` | source | For every p=(x,t) with 0<t<T, the genuine time derivative minus the Hessian trace is zero. |
| `hinit` | source | For every x, u(x,0)=g(x). |
| `A : ℝ` | source | One global growth coefficient. |
| `a : ℝ` | source | One global growth exponent. |
| `hA : 0 < A` | source | Strict positivity in (24). |
| `ha : 0 < a` | source | Strict positivity in (24). |
| `hgrowth` | source | For every x and every t∈[0,T], u(x,t)≤A exp(a‖x‖²). |
| Conclusion `M : ℝ` | source | Every proposed real upper bound of g. |
| Conclusion premise `∀ x, g x ≤ M` | source | Equivalent upper-bound formulation of the source supremum assertion. |
| Conclusion `p` and `p∈ℝⁿ×[0,T]` | source | Every point in the source conclusion domain. |

## Source against note and Lean

The source's full Cauchy maximum principle is present, with precisely the one-sided exponential bound (an absolute-value bound is not imposed). The note and both the production signature in `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean:880` and the independent challenge agree. Their three conclusions faithfully encode the extended-real supremum assertion: the initial image is contained in the strip image; preservation of every upper bound gives the reverse inequality when bounded; the boundedness equivalence handles +∞ explicitly. Thus the extra conditional-real `sSup` equality cannot be the only reason the theorem holds. Both images are nonempty, since Rⁿ contains zero and 0∈[0,T]. The note explicitly says “conditional real suprema”; its Fidelity explains the unbounded-set convention.

The six regularity hypotheses exactly unpack Evans Appendix A.3. In finite dimension continuity of all coordinate partials is equivalent to continuity of the Fréchet derivatives. At T the time derivative is taken within (0,T], so no extension regularity past T is assumed. The PDE is required only at 0<t<T, exactly as equation (23). Total values outside the closed strip impose no extra premise. No project bundle is used in the statement; the proof's internal `IsCauchyC21` is merely the same conjunction, not an additional assumption.

Constants and witnesses: A,a may depend on u and T but are uniform in x,t. M is universally quantified and independent of the point being bounded. No unknown output constants or witnesses occur. This matches the source. A proof sketch independent of Lean is Evans's backwards Gaussian barrier on a short strip, followed by subdivision into intervals of length less than 1/(4a).

## Definitions, vacuity, junk values, readability and traps

All statement operators are Mathlib primitives. Their body/carrier, representative independence, characterization and choice checks pass in this use: ordinary real functions, Euclidean derivatives, set images and conditional suprema; no quotient representatives or choice-defined object enters. Constant solutions u=g=c with A=max(1,|c|), a=1, n=1, T=1 witness non-vacuity. Spatial C² makes both Fréchet derivatives genuine. The time C¹ hypothesis gives a genuine two-sided derivative on the PDE's open-time domain. There is no integral or division. The boundedness clause prevents the unbounded-supremum junk trap. The target is the entire maximum principle, and the explicit derivative regularity is readable standard C^{2,1} mathematics. None of the compact-support, L∞ duality, vector-target or L¹ weak-compactness traps occurs.


## Mechanical coherence and verification scope

`python3 tools/mfg.py coherence` was run read-only by the coordinating auditor. It exited 1 because the built book edition and built status edition are out of date. Its only named warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters open tasks; it also reported 388 upstream declarations without notes in aggregate. It emitted no warning naming this statement and no nullary-Prop warning. The statement and every project-defined object it uses were inspected for hidden assumptions; no fixed zero-argument proposition is assumed here. This is a source/statement fidelity audit, not a fresh compilation or kernel replay. No audit/approval command, source edit or git-writing command was run.
