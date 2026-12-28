# WeakStar-Norm-LSC — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), 3.13(iii), p. 63; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: E is an arbitrary real Banach space (section 3.2, printed p. 57; real scalars are used throughout). E′ is the continuous real linear dual with its operator norm. Weak convergence means convergence against every member of E′, and weak-* convergence means convergence at every x in E (pp. 57–58, 62–63). For every sequence φ_n in E′ and every φ in E′, assume φ_n(x)→φ(x) for every x in E. Then ||φ||≤liminf_n ||φ_n||. The same item establishes boundedness, so the lower limit is finite.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Allows the carrier to live in any universe. |
| `E : Type*` | source | Arbitrary carrier of the source space. |
| `NormedAddCommGroup E` | standing | Normed additive structure of the source Banach space. |
| `NormedSpace ℝ E` | standing | Real scalar multiplication, compatible with the norm. |
| `CompleteSpace E` | standing | E is Banach in source section 3.2, retained in section 3.4. |
| `f : ℕ → StrongDual ℝ E` | source | Arbitrary sequence of continuous linear functionals. |
| `f₀ : StrongDual ℝ E` | source | Specified weak-* limit. |
| `hweak` | source | Convergence at every fixed vector. |
| dummy `x : E` inside `hweak` | source | Universal test vector, chosen before the sequence limit. |
| `n : ℕ` in evaluation and norm sequences | typing | Source sequence index. |

Verdict: PASS

Source against note and Lean. The norm inequality is exactly the second conclusion of Proposition 3.13(iii), with E Banach. Pointwise convergence on E is weak-* convergence of the continuous dual; the `StrongDual` name does not make this hypothesis norm convergence. The note deliberately extracts the lower-semicontinuity result from the joint boundedness/inequality proposition.

Independent proof. Uniform boundedness yields sup_n||f_n||<∞. Let L=liminf_n||f_n||. For every x with ||x||≤1, convergence of f_n(x) and |f_n(x)|≤||f_n|| imply |f₀(x)|≤L. Supremizing over the unit ball gives ||f₀||≤L. At x=0 the estimate is automatic, so no division by zero is needed.

Junk, vacuity, and dependencies. The real norm sequence is bounded above and bounded below by zero; `Filter.liminf` therefore has its usual finite meaning, rather than a fallback outside the conditionally complete range. Constant nonzero functionals on ℝ give a nonvacuous example. There are no existential constants or witnesses in the conclusion; the coefficient is 1 and depends on no data. The source's completeness assumption remains appropriate for this real-valued lower-limit formulation.

Readability, strength, and known traps. The whole sequence's lower limit is used, with no boundedness hypothesis smuggled in. This is the full stated lower-semicontinuity property, not norm convergence of the dual sequence. There are no representatives, integrals, derivatives, L∞-dual identifications or vector-valued Lp hypotheses to misread.

Definitions and closure. `StrongDual ℝ E` is the continuous real linear dual with the operator-norm topology, not the weak-* topology. Weak convergence is expressed explicitly by testing every functional; weak-* convergence explicitly tests every vector. These have the bodies, carriers, and universal quantifiers in Brezis. They do not depend on representatives or arbitrary witnesses. The exported statement closure contains the target theorem only: no project-defined bundle, additional field, or argument-free proposition is hidden in it. These are theorems, not definition notes, so separate definition verdicts are not applicable.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. The global command exited 1 because the built book edition is out of date, and also printed three unrelated paper-task warnings and an aggregate notice of 388 undocumented upstream declarations; that is not a passing global coherence result. The production and challenge exported statement expressions are identical, and the actual source signatures and note's displayed signature agree. This audit does not claim a new Lean build or kernel replay.

