# Fidelity comparison: Heat-Cauchy-Uniqueness

Auditor: codex. Source: `literature/books/foundations/Evans2010.pdf`, Evans, *Partial Differential Equations*, second edition (2010). The cited source pages and Appendix A conventions were inspected before the Lean/challenges. Citation-locating excerpts from the notes were seen first; the premises below were written before examining their complete statements. No other comparison was consulted.

## Source premises recorded first

Evans §2.3.3, Theorem 7, printed p.59 (PDF p.75): fix positive dimension n, T>0, g continuous on R^n and f continuous on R^n×[0,T]. There is at most one u∈C^{2,1}(R^n×(0,T])∩C(R^n×[0,T]) solving u_t−Δu=f on R^n×(0,T) and u(x,0)=g(x), in the class with |u(x,t)|≤A exp(a|x|²) for some A,a>0 uniform in (x,t). For pairwise uniqueness the two solutions may have different growth constants. Equality holds on the entire closed strip. Appendix A.3 p.702 requires joint continuity of the indicated partial derivatives, including up to the terminal time.

Verdict: PASS

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `hn : 0 < n` | standing | Evans uses positive dimension. |
| `T : ℝ` | source | Arbitrary terminal time. |
| `hT : 0 < T` | source | The strip has positive duration. |
| `f` | source | Prescribed forcing. |
| `g` | source | Prescribed initial datum. |
| `hf_cont` | source | f continuous on ℝⁿ×[0,T]. |
| `hg_cont` | source | g continuous on ℝⁿ. |
| `u₁` | source | First arbitrary candidate solution. |
| `u₂` | source | Second arbitrary candidate solution. |
| `hu₁x` | source | Spatial C² slices, for every time in (0,T]. |
| `hu₁t` | source | Temporal C¹ slices, for every spatial point. |
| `hu₁x_cont` | source | Every first coordinate derivative is jointly continuous, i∈Fin n. |
| `hu₁xx_cont` | source | Every second coordinate derivative is jointly continuous, i,j∈Fin n. |
| `hu₁t_cont` | source | The within-(0,T] time derivative is jointly continuous. |
| `hu₁c` | source | The solution is continuous on the closed strip/cylinder. |
| `hu₂x` | source | Spatial C² slices, for every time in (0,T]. |
| `hu₂t` | source | Temporal C¹ slices, for every spatial point. |
| `hu₂x_cont` | source | Every first coordinate derivative is jointly continuous, i∈Fin n. |
| `hu₂xx_cont` | source | Every second coordinate derivative is jointly continuous, i,j∈Fin n. |
| `hu₂t_cont` | source | The within-(0,T] time derivative is jointly continuous. |
| `hu₂c` | source | The solution is continuous on the closed strip/cylinder. |
| `hpde₁` | source | For every p in ℝⁿ×(0,T), (u₁)_t−Δu₁=f. |
| `hinit₁` | source | For every x, u₁(x,0)=g(x). |
| `hpde₂` | source | For every p in ℝⁿ×(0,T), (u₂)_t−Δu₂=f. |
| `hinit₂` | source | For every x, u₂(x,0)=g(x). |
| `A₁ : ℝ` | source | A global growth parameter for the indicated solution. |
| `a₁ : ℝ` | source | A global growth parameter for the indicated solution. |
| `A₂ : ℝ` | source | A global growth parameter for the indicated solution. |
| `a₂ : ℝ` | source | A global growth parameter for the indicated solution. |
| `hA₁` | source | The corresponding growth parameter is strictly positive. |
| `ha₁` | source | The corresponding growth parameter is strictly positive. |
| `hA₂` | source | The corresponding growth parameter is strictly positive. |
| `ha₂` | source | The corresponding growth parameter is strictly positive. |
| `hgrowth₁` | source | For every x and t∈[0,T], the absolute value of u₁ is at most A₁exp(a₁‖x‖²). |
| `hgrowth₂` | source | For every x and t∈[0,T], the absolute value of u₂ is at most A₂exp(a₂‖x‖²). |
| Conclusion `p` | source | Arbitrary point. |
| Conclusion premise `p∈ℝⁿ×[0,T]` | source | Equality on the entire closed strip. |

## Source against note and Lean

Evans Theorem 7, the Statement, the production signature at `lean/PDEBase/Parabolic/HeatCauchyMaximum.lean:1041`, and its independent challenge agree. Pairwise equality of arbitrary candidates is exactly at-most-one, not an existence claim. Independent constants for the two candidates correctly express membership in a growth class where constants are allowed to depend on the solution. Requiring common constants instead would still be equivalent by taking A=A₁+A₂ and a=max(a₁,a₂), but the present statement makes this dependence transparent. Continuous f and g are explicitly retained from the source even though cancellation renders them unnecessary to the proof.

The regularity includes joint continuity of all spatial partials and the within-interval time derivative, not merely separate slice regularity. At t=T the regularity is one-sided, and the PDE uses unrestricted `deriv` only for 0<t<T. Equality includes both time endpoints; its quantifiers do not assert equality at arbitrary outside times. No project bundle appears in the statement.

Constants and witnesses: A₁,a₁ may depend on u₁ and A₂,a₂ on u₂, all uniform in x,t. The conclusion introduces no constants or witnesses. Independently, w=u₁−u₂ is caloric, initially zero, and both w and −w have the upper growth bound (A₁+A₂)exp(max(a₁,a₂)|x|²). The maximum principle applied twice gives w=0.

## Definitions, vacuity, junk values, readability and traps

The definitions/body and carrier checks pass: ordinary total real-valued functions used only on their specified subsets, Euclidean Hessian trace and interval time derivative. There are no representatives or arbitrary choices. With n=T=1, f=g=u₁=u₂=0 and every growth constant 1, all hypotheses hold. Spatial C² and temporal C¹ on an interval neighborhood of each PDE time exclude default-zero `fderiv`/`deriv`. Within-derivative continuity at T is meaningful because (0,T] has a unique tangent derivative. No integral, division or supremum occurs. The theorem is full Cauchy uniqueness in the cited class, not a weak substitute. Compact-support, duality, vector-valued and L¹ compactness traps do not arise.


## Mechanical coherence and verification scope

`python3 tools/mfg.py coherence` was run read-only by the coordinating auditor. It exited 1 because the built book edition and built status edition are out of date. Its only named warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters open tasks; it also reported 388 upstream declarations without notes in aggregate. It emitted no warning naming this statement and no nullary-Prop warning. The statement and every project-defined object it uses were inspected for hidden assumptions; no fixed zero-argument proposition is assumed here. This is a source/statement fidelity audit, not a fresh compilation or kernel replay. No audit/approval command, source edit or git-writing command was run.
