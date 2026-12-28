# Fidelity comparison: Stampacchia-Complex

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Brezis, literature/books/foundations/Brezis2011.pdf, §11.4 Proposition 11.28, printed p. 365, (13)–(16): H is a complex Hilbert space, a is linear in its first variable and conjugate-linear in the second, jointly continuous/bounded, and Re a(u,u)≥α‖u‖² for all u, for some α>0. For every nonempty closed convex K⊆H and every continuous complex-linear functional φ, there exists exactly one u∈K with Re a(u,v−u)≥Re φ(v−u) for every v∈K. Convexity is over ℝ, as explained through the real Hilbert space H_R on p. 364. α and the continuity bound belong to a, not to u or v.

Verdict: PASS — The sesquilinearity, real convexity, coercivity and unique variational-inequality solution match Proposition 11.28.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| H : Type* | typing | Ambient carrier |
| [NormedAddCommGroup H] | standing | Hilbert-space norm and additive structure |
| [InnerProductSpace ℂ H] | standing | Complex Hilbert convention, Brezis §11.4 |
| [CompleteSpace H] | standing | Completeness of the Hilbert space |
| a : H →L[ℂ] H →L⋆[ℂ] ℂ | source | Bounded sesquilinear form, (13)–(14); star-linear second argument |
| α : ℝ | source | Coercivity constant in (15) |
| hα : 0<α | source | Strictly positive coercivity |
| ha : ∀ u, α‖u‖²≤Re a(u,u) | source | Coercivity (15), all vectors |
| K : Set H | source | Constraint set |
| hne : K.Nonempty | source | Nonempty constraint |
| hK : IsClosed K | source | Closed constraint |
| hconv : Convex ℝ K | source | Real convexity, through H_R |
| φ : StrongDual ℂ H | source | Arbitrary bounded complex-linear functional |
| u in ∃! | source | Unique solution for fixed a,K,φ |
| u∈K | source | Constraint is inside the unique-solution predicate |
| v in ∀ v∈K | source | Every comparison point |
| v∈K | source | Comparison is restricted to the constraint |

## Source → note → Lean

Read `lean/AnalysisBase/FunctionalAnalysis/ComplexStampacchia.lean:94` and the challenge; their source signatures agree after whitespace normalization. The note gives all assumptions and the exact inequality orientation. I additionally rendered Brezis PDF page 380, printed p. 365: (13) has a conjugation over the second-variable expression, and the Hermitian condition has a conjugation too. Plain PDF text extraction loses these bars. The Lean `→L⋆[ℂ]` correctly encodes them. `StrongDual ℂ H` is the continuous complex-linear functional space, not an arbitrary algebraic dual.

Independent proof: on the underlying real Hilbert space set b(u,v)=Re a(u,v), ℓ(v)=Re φ(v). Then b is bounded real-bilinear and b(u,u)≥α‖u‖². Represent b by a bounded strongly monotone operator A. Projection onto the nonempty closed convex set K makes u↦P_K(u−ρ(Au−ℓ#)) a contraction for sufficiently small positive ρ. Its unique fixed point is exactly the stated variational inequality. Alternatively this is the real Stampacchia theorem. This checks that real convexity is sufficient, with no mistaken complex-convex requirement.

The solution depends on a,K,φ and the Hilbert structure; α is a coercivity certificate, not additional solution data. There is no universal estimate or numerical constant with a hidden dependency. All bundles in the signature are upstream Mathlib types, not project-defined structures. No axiom-like project predicate is assumed.

Non-vacuity: H=ℂ, a(u,v)=u·conj(v), α=1, K=H, φ=0 gives unique u=0; K={0} works too. The source's convention of inner product linearity in the first slot is represented directly by the form rather than confused with Mathlib's inner-product slot convention. No integrals, derivatives, variable denominators, infima or representatives occur. The result asserts existence and uniqueness, not merely uniqueness conditional on a solution; it is the full cited theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. Inspection of the project definitions used here found no fixed zero-argument proposition assumed in the statement. No fresh build or kernel replay was performed, and no audit/approval command or other system’s comparison was used.
