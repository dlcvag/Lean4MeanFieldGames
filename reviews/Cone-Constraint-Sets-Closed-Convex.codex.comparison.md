# Fidelity comparison (codex), 2026-11-23

## Source premises reconstructed before the note and Lean

The source was inspected visually in `literature/books/foundations/EkelandTemam1999.pdf`; its PDF page number is printed page + 15. Only citation metadata was used to locate it. This section was written before opening the note's statement, production declaration, or challenge. No other system's comparison was consulted.

Ekeland–Temam III §5, printed pp. 62–66, works over real paired locally convex topological vector spaces V,V* and Y,Y*. A is a nonempty closed convex subset of V; J:A→ℝ is convex and lower semicontinuous (5.10). C⊆Y is a closed convex cone containing zero, with y≤z meaning z−y∈C; no salience assumption is imposed. B:A→Y may be nonlinear and is C-convex: B(tu+(1−t)v)≤tB(u)+(1−t)B(v), for every u,v∈A and 0<t<1 (5.11). For every continuous positive functional p* (nonnegative on C), u↦p*(Bu) is lower semicontinuous on A (5.12). There exists a feasible u∈A with Bu≤0 (5.13). Quantification of all points and positive functionals is universal unless explicitly existential. Values outside A are extended by +∞.

Lemma III.5.1, printed pp. 64–65, says that for every p∈Y, the set E_p={u∈A:Bu≤p} is closed and convex, and that E={(u,p):u∈A, Bu≤p} is closed and convex in V×Y. J and feasibility are standing setup but not needed to establish this geometric conclusion. The order is equivalently tested against every positive continuous functional by (5.9). There is no continuity requirement on B beyond (5.12).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe levels for V and Y | typing | Universe polymorphism has no mathematical content. |
| V : Type* | standing | Primal real vector space. |
| Y : Type* | standing | Perturbation real vector space. |
| NormedAddCommGroup V | ruled | plan.md section 7, Restricted statements and project lemmas (owner decision, 22 November 2026): the normed specialization is expressly disclosed in this note. |
| NormedSpace ℝ V | typing | Scalar action compatible with that real normed-space structure. |
| NormedAddCommGroup Y | ruled | plan.md section 7, Restricted statements and project lemmas (owner decision, 22 November 2026): disclosed normed specialization of the source locally convex setting. |
| NormedSpace ℝ Y | typing | Real scalar compatibility. |
| A : Set V | source | Constraint domain in III §5. |
| hA_closed : IsClosed A | source | A is closed, p. 63. |
| hA_conv : Convex ℝ A | source | A is convex, p. 63. |
| K : PointedCone ℝ Y | source | Closed convex cone containing zero; source pp. 62–63. Pointed here means contains zero, not salience. |
| K carrier | source | The subset C of Y in the source. |
| K.zero_mem | source | Source pointed-cone convention, p. 62. |
| K.add_mem | source | Convexity and positive scaling imply closure under addition. |
| K.smul_mem for nonnegative scalars | source | Positive scaling plus zero membership; equivalent to source convention. |
| hK_closed : IsClosed ↑K | source | Closedness in §5 setup. |
| B : V → Y | source | B is specified on A; a total extension has no observable effect outside A. |
| hB_conv | source | Equation (5.11), in equivalent two-weight notation. |
| hB_conv.u | source | Arbitrary first u∈A. |
| hB_conv proof u∈A | source | Restricts the first point to A. |
| hB_conv.v | source | Arbitrary second v∈A. |
| hB_conv proof v∈A | source | Restricts the second point to A. |
| hB_conv.a | source | First convex weight. |
| hB_conv.b | typing | Second weight makes b=1−a explicit. |
| hB_conv 0≤a | source | Source 0<a<1 with automatic endpoint cases. |
| hB_conv 0≤b | source | Source 0<a<1 with automatic endpoint cases. |
| hB_conv a+b=1 | source | Convex-combination normalization. |
| hB_lsc | source | Equation (5.12), lower semicontinuity of every positive scalarization. |
| hB_lsc.q : StrongDual ℝ Y | source | Universally quantified continuous functional. |
| hB_lsc proof q∈K* | source | Positive on K, precisely the source dual cone. |
| conclusion p : Y | source | All perturbations, Lemma III.5.1(i). |
| slice bound variable u : V | typing | Set-builder variable, with membership in A explicitly required. |
| joint-set bound variable w : V×Y | typing | Packages the source pair (u,p). |

## Source against note; note against Lean

Verdict: PASS

Both slice and joint-set conclusions are present. The note explicitly distinguishes the source's locally convex dual pairs from its normed-space specialization; its Statement names real normed spaces, so the restriction qualifies under plan.md section 7's 22 November ruling. Removing nonemptiness of A and primal feasibility is a genuine strengthening, correctly disclosed, and neither enters the argument: the empty set is closed and convex. The nonempty cases still prove the full geometric conclusion, not merely an auxiliary implication assuming closedness of the desired sets.

Independent proof sketch for the changed hypotheses: by separation of the closed convex cone, p−B(u)∈K iff q(Bu)≤q(p) for every q∈K*. The joint set is the intersection of the inverse images of the closed epigraphs of the scalarizations on closed A. It is convex by the displayed cone-convexity condition and cone addition. Each slice is an affine continuous preimage. No feasibility witness or J is used. Endpoints of the two-weight condition follow from 0∈K, so changing 0<t<1 to nonnegative a,b with sum one adds no assumption.

Definition checks: **body PASS** for both set comprehensions and dual positivity; **carrier PASS**, subsets of V and V×Y; **representatives PASS**, no quotient or representative is used; **characterization PASS**, the cone preorder has the same sign p−Bu as (5.1); **choice PASS**, no arbitrary choice or fallback enters. `PointedCone` is Mathlib's submodule over nonnegative scalars, with carrier, zero, addition and nonnegative scaling, not an extra separation/salience axiom. There is no project-defined structure with hidden fields.

There are no existential constants or witnesses; all perturbations p are covered uniformly. Hypotheses are satisfiable with V=Y=ℝ, A=ℝ, K=[0,∞), B(u)=u²; also A=∅ is legitimate. No integrals, derivatives, division, infinity conversion or hidden finite-dimensional assumption occurs. The assertion is readable as standard cone convexity and scalar lower semicontinuity. None of the support, L∞ duality, vector-target or L¹ weak compactness traps is used.

## Mechanical and scope checks

The production declaration and the independent challenge have matching binders and conclusions. The source citation key `Ekeland` was checked in `bibliography/mfgv10_nn.bib` against the local 1999 SIAM volume. `docs/SPEC_CHANGES.md` contains no cone-specific scope ruling. No other comparison was read. The read-only `mfg.py coherence` run reported no warning for this declaration and no zero-argument-Prop warning in its closure. Its nonzero global exit concerned the built book being out of date; unrelated task-status and upstream-note coverage warnings do not certify or refute this statement. No build or recording command was run for this comparison.
