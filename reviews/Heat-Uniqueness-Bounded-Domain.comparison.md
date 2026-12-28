# Fidelity comparison: Heat-Uniqueness-Bounded-Domain

Auditor: codex. Source: `literature/books/foundations/Evans2010.pdf`, Evans, *Partial Differential Equations*, second edition (2010). The cited source pages and Appendix A conventions were inspected before the Lean/challenges. Citation-locating excerpts from the notes were seen first; the premises below were written before examining their complete statements. No other comparison was consulted.

## Source premises recorded first

Evans §2.3.3, Theorem 5, printed p.57 (PDF p.73), with §2.3.2 p.51 and Appendix A.2 p.699: fix positive dimension n, bounded open U⊂R^n and T>0; U_T=U×(0,T], Γ_T=closure(U_T)\U_T. For every f∈C(U_T), g∈C(Γ_T), there is at most one real-valued u∈C^{2,1}(U_T)∩C(closure(U_T)) satisfying u_t−Δu=f on U_T and u=g on Γ_T. No smooth boundary or connectedness assumption is needed for this uniqueness assertion. Appendix A.3 p.702 defines C^{2,1} by joint continuity of u,D_xu,D_x²u,u_t (including at the top).

Verdict: PASS

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `hn` | standing | Positive dimension. |
| `U` | source | Spatial domain. |
| `hU` | source | U is open. |
| `hUb` | source | U is bounded. |
| `hUne` | standing | Nonempty domain convention; the empty-domain equality would be vacuous. |
| `T` | source | Terminal time. |
| `hT` | source | T>0. |
| `f` | source | Forcing, represented by an arbitrary total extension. |
| `g` | source | Boundary data, represented by an arbitrary total extension. |
| `hf_cont` | source | Continuous on U×(0,T]. |
| `hg_cont` | source | Continuous on the parabolic boundary. |
| `u₁` | source | First candidate solution. |
| `u₂` | source | Second candidate solution. |
| `hu₁x` | source | Spatial C² slices on U, for every time in (0,T]. |
| `hu₁t` | source | Temporal C¹ slices, for every x∈U. |
| `hu₁x_cont` | source | Every first coordinate derivative is jointly continuous, i∈Fin n. |
| `hu₁xx_cont` | source | Every second coordinate derivative is jointly continuous, i,j∈Fin n. |
| `hu₁t_cont` | source | The within-(0,T] time derivative is jointly continuous. |
| `hu₁c` | source | The solution is continuous on the closed strip/cylinder. |
| `hu₂x` | source | Spatial C² slices on U, for every time in (0,T]. |
| `hu₂t` | source | Temporal C¹ slices, for every x∈U. |
| `hu₂x_cont` | source | Every first coordinate derivative is jointly continuous, i∈Fin n. |
| `hu₂xx_cont` | source | Every second coordinate derivative is jointly continuous, i,j∈Fin n. |
| `hu₂t_cont` | source | The within-(0,T] time derivative is jointly continuous. |
| `hu₂c` | source | The solution is continuous on the closed strip/cylinder. |
| `hpde₁` | source | For every p∈U×(0,T], the within-time derivative minus the spatial Hessian trace equals f(p). |
| `hbd₁` | source | For every p on (closure U×{0})∪(frontier U×[0,T]), u₁(p)=g(p). |
| `hpde₂` | source | For every p∈U×(0,T], the within-time derivative minus the spatial Hessian trace equals f(p). |
| `hbd₂` | source | For every p on (closure U×{0})∪(frontier U×[0,T]), u₂(p)=g(p). |
| Conclusion `p` | source | Arbitrary space-time point. |
| Conclusion premise `p∈closure(U×(0,T])` | source | Entire closed-cylinder equality. |

## Source against note and Lean

The production signature `lean/PDEBase/Parabolic/HeatUniqueness.lean:43` and `Challenges/PDEBase/Parabolic/HeatUniqueness.lean:23` match the note. For open U and T>0, `closure(U×(0,T])=closure U×[0,T]`, and its difference from U×(0,T] is exactly `(closure U×{0})∪(frontier U×[0,T])`. Thus the boundary really is Evans's Γ_T, excluding the interior of the terminal face. The time derivative is `derivWithin` on (0,T], including its genuine left derivative at T. This is the Appendix A convention, not an artificial requirement of a smooth extension beyond the final time. The source has no connectedness or smooth-boundary requirement here; Lean imposes neither. Nonempty U makes the usual domain convention explicit without losing a nontrivial case.

The note spells out all parts of C^{2,1}: spatial C², time C¹ and joint continuity of partials, plus continuity of u on the closed cylinder. Real-valued total functions cause no strengthening, since outside values are unrestricted and derivatives are taken only where U is a neighborhood or within the time interval. Both data-continuity hypotheses come directly from Theorem 5. There are no project bundles in this signature. No existence is asserted. Constants/witnesses: none in the conclusion; equality depends only on common f,g and the given domain/time. An independent proof applies the parabolic maximum principle to both signs of u₁−u₂.

## Definitions, vacuity, junk values, readability and traps

Body/carrier/characterization checks pass for the Euclidean derivatives and explicit boundary sets. There are no quotients, representative dependence or choice-defined values. Take U=(−1,1)⊂ℝ, T=1 and f=g=u₁=u₂=0 for non-vacuity. Openness of U and C² slices prevent junk spatial derivatives. T>0 and the C¹ within-time hypothesis give a unique genuine derivative at each time in (0,T], including the left-hand derivative at the top T. No integral, division or conditional supremum appears. All assumptions are standard classical PDE conditions, and the target gives the full source uniqueness assertion. None of the listed support/duality/vector-target/L¹ compactness traps occurs.


## Mechanical coherence and verification scope

`python3 tools/mfg.py coherence` was run read-only by the coordinating auditor. It exited 1 because the built book edition and built status edition are out of date. Its only named warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters open tasks; it also reported 388 upstream declarations without notes in aggregate. It emitted no warning naming this statement and no nullary-Prop warning. The statement and every project-defined object it uses were inspected for hidden assumptions; no fixed zero-argument proposition is assumed here. This is a source/statement fidelity audit, not a fresh compilation or kernel replay. No audit/approval command, source edit or git-writing command was run.
