# Fidelity comparison: Spacetime-Coupling-Pos-Of-StrictMono

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, §1.1.5, printed p. 13, (1.22): for every distinct probability distributions m₁,m₂, Lasry–Lions strict monotonicity is ∫[F(x,m₁)−F(x,m₂)](m₁−m₂)>0. Theorem 1.3 assumes that condition to deduce uniqueness of classical MFG solutions. The source says the local case is analogous; it does not print a theorem on arbitrary spacetime functions. For continuous local strictly increasing coupling, pointwise pairing is nonnegative and positive wherever the densities differ; obtaining strictly positive integral requires difference on a set of positive measure, and positive time length.

Verdict: FAIL — The mathematics and Lean agree, but this unprinted sufficient-condition lemma is not identified/tagged as a project lemma as section 7 requires.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| d : ℕ | ruled | plan.md section 14; independent proof of the concrete generalization below; concrete periodic coordinates |
| T : ℝ | standing | Time parameter |
| hT : 0<T | standing | Nontrivial horizon |
| F | ruled | plan.md section 14; independent proof of the concrete generalization below; local spacetime coupling |
| m₁ | ruled | plan.md section 14; independent proof of the concrete generalization below; arbitrary continuous function, not necessarily a probability density |
| m₂ | ruled | plan.md section 14; independent proof of the concrete generalization below; same extension |
| hm₁_per | standing | Periodic spatial setting |
| hm₂_per | standing | Periodic spatial setting |
| hm₁_cont | ruled | plan.md §7, owner decision of 22 November 2026 allowing explicitly stated restricted smooth cases; continuous special setting |
| hm₂_cont | ruled | plan.md §7, owner decision of 22 November 2026 allowing explicitly stated restricted smooth cases; continuous special setting |
| hF_cont | ruled | plan.md §7, owner decision of 22 November 2026 allowing explicitly stated restricted smooth cases; continuous special setting |
| hF_mono | ruled | plan.md section 14; independent proof of the concrete generalization below; independently checked sufficient condition, not source equation (1.22) |
| hdiff | source | Distinctness required for strict positivity |
| t in hdiff | typing | Witness time, allowed in [0,T] |
| t∈[0,T] in hdiff | standing | Closed time cylinder |
| x in hdiff | typing | Witness point in Euclidean cover |
| IsPeriodic: k : Fin d→ℤ | standing | Integer lattice |
| IsPeriodic: x | typing | Every evaluation point |

## Source → note → Lean

Read `lean/MFG/Uniqueness/TimeDependent.lean:642`, the challenge, and `AnalysisBase/Spec/Domains/Torus.lean`. The source and challenge signatures agree after whitespace normalization. The note accurately includes T>0, global joint continuity, periodicity of both densities on [0,T], strict increase only for interior times, and a difference witness allowed on the closed-time boundary. The unit cell is precisely (0,1]^d. Periodicity of F itself is not assumed or needed.

The failure is source classification, not a false analytic inequality. GPV (1.22) defines a condition on distinct probability distributions; it does not state the present theorem deriving spacetime positivity from pointwise strict increase for arbitrary real-valued functions. The note says it “connects” to (1.22), but does not say no source prints it and lacks `project-lemma`. Under plan.md §7, owner decision of 22 November 2026, both are required for a source-free consequence. The table's section-14 classifications justify the mathematical extension; they do not authenticate an unprinted source theorem.

Counterexample to treating it as a restatement of (1.22): T=1, F(t,x,r)=r, m₁=1, m₂=0 satisfy this theorem and give pairing 1, whereas m₂ is not a probability distribution, so that pair is not even in the quantifier domain of GPV (1.22). Conversely GPV allows nonlocal couplings and does not require this pointwise StrictMono hypothesis. A derivative/consequence label is essential. This example separates the claims, not refutes the Lean theorem; I found no counterexample to that theorem.

## Independent proof and traps

The pairing g is continuous and nonnegative on interior times by strict monotonicity. Difference at a time endpoint persists at nearby interior times because T>0. Translate its spatial location into the closed unit cell using periodicity of m₁,m₂, then perturb into the open cell while preserving the difference. Strict monotonicity of F at the new point gives g>0 there. A small interior spacetime neighborhood has positive product Lebesgue measure; continuity makes its integral positive. The integrand is bounded on the compact closed cylinder, so Fubini and both iterated Bochner integrals are genuine. For d=0 the spatial point carries zero-dimensional Lebesgue mass 1; the argument reduces to time and still works.

No numerical lower bound uniform over the data is asserted. The only existential witnesses are the difference time and point in the hypothesis. `IsPeriodic` is the literal integer-translation identity, not a PDE bundle. `euclideanCell` is the half-open unit cell; its boundary is null. The target is useful and readable, not a surrogate for a full MFG uniqueness theorem. No fderiv, denominator, L∞ duality, or weak-L¹ compactness trap occurs. Recommended correction is limited to source/provenance labeling, without changing the challenge.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. Inspection of the project definitions used here found no fixed zero-argument proposition assumed in the statement. No fresh build or kernel replay was performed, and no audit/approval command or other system’s comparison was used.
