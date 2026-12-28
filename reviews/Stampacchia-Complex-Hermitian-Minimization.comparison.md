# Fidelity comparison: Stampacchia-Complex-Hermitian-Minimization

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Brezis, literature/books/foundations/Brezis2011.pdf, §11.4 Proposition 11.28, printed p. 365, Moreover clause: retain all assumptions (13)–(16): complex Hilbert H, continuous sesquilinear coercive a, nonempty closed real-convex K, arbitrary continuous linear φ. If a(v,w)=conj(a(w,v)) for all v,w, the unique variational-inequality solution u is characterized by u∈K and E(u)=min_{v∈K}E(v), E(v)=a(v,v)/2−Re φ(v). The Hermitian diagonal is real. Existence and uniqueness are part of the characterization; an infimum must be finite and attained, rather than Lean's empty/unbounded infimum fallback.

Verdict: PASS — The unique attained infimum and its iff characterization are the full Hermitian clause, with a genuine finite infimum.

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
| hsym : ∀ v w, a v w=conj(a w v) | source | Hermitian symmetry in the Moreover clause |
| v in hsym | source | All vectors |
| w in hsym | source | All vectors |
| u in ∃! | source | Unique minimizing point |
| u∈K in attainment | source | Minimizer lies in K |
| v : K in the infimum | typing | Subtype indexing the source minimum |
| u in the final ∀ | source | Every candidate solution/minimizer |
| v in variational inequality | source | Every comparison point |
| v∈K in variational inequality | source | Constraint |
| u∈K in both sides of iff | source | Neither direction loses admissibility |

## Source → note → Lean

Read `lean/AnalysisBase/FunctionalAnalysis/ComplexStampacchia.lean:119` and the challenge. Their source signatures agree after whitespace normalization. Brezis PDF page 380 (printed 365) was rendered to verify the conjugation bar in the Hermitian condition. The note's two numbered clauses match the two Lean conjuncts: unique attainment and characterization of every candidate u. Hermitian a(u,u) is real, so taking its real part is faithful; the energy coefficient is 1/2, with the correct minus sign on Re φ.

Independent argument: with b=Re a and ℓ=Re φ, symmetry gives
E(v)−E(u)=b(u,v−u)−ℓ(v−u)+(1/2)b(v−u,v−u).
A VI solution therefore minimizes E, strictly unless v=u because α>0. Conversely differentiating E(u+t(v−u)) at t=0⁺ along a segment in K proves the VI. Existence follows from complex Stampacchia. This covers both directions and existence, not just an inequality at a hypothesized minimizer.

The real infimum is not an empty-set/unbounded-below fallback: K is nonempty and E(v)≥(α/2)‖v‖²−‖φ‖‖v‖≥−‖φ‖²/(2α). Thus `⨅ v : K, ...` is the ordinary finite infimum. Its attainment is separately asserted. The unique u depends only on a,K,φ; no parameter-uniform bound is claimed. Non-vacuity is witnessed by H=ℂ, a(u,v)=u·conj(v), K=H, φ=0, α=1. There are no derivatives or integrals in the signature, no chosen representatives, and no project-defined hypothesis bundles. The note is readable without Lean's conditional-infimum convention and does not weaken the source's minimum to mere lower boundedness.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. Inspection of the project definitions used here found no fixed zero-argument proposition assumed in the statement. No fresh build or kernel replay was performed, and no audit/approval command or other system’s comparison was used.
