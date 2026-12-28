# Weak-Norm-LSC — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), 3.5(iii), p. 58; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: E is an arbitrary real Banach space (section 3.2, printed p. 57; real scalars are used throughout). E′ is the continuous real linear dual with its operator norm. Weak convergence means convergence against every member of E′, and weak-* convergence means convergence at every x in E (pp. 57–58, 62–63). For every sequence u_n in E and every x in E, if for every continuous linear functional φ one has φ(u_n) → φ(x), then ||x|| ≤ liminf_n ||u_n||. The same item also establishes boundedness of the sequence. No bound or norm-convergence hypothesis is supplied.

Order disclosure: the initial citation lookup displayed this note, including its generated signature, before this source reconstruction. The reconstruction above was checked independently against the source; production Lean and challenge had not been opened.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Allows the carrier to live in any universe. |
| `E : Type*` | source | Arbitrary carrier of the source space. |
| `NormedAddCommGroup E` | ruled | Real normed-space setting; completeness is dropped under plan.md section 14, justified below. |
| `NormedSpace ℝ E` | standing | Real scalar multiplication, compatible with the norm. |
| `u : ℕ → E` | source | Arbitrary sequence. |
| `x : E` | source | Specified weak limit. |
| `hweak` | source | For every continuous linear functional, its evaluations converge. |
| `f : StrongDual ℝ E` inside `hweak` | source | All continuous real linear functionals, not a selected family. |
| `n : ℕ` in evaluation and norm sequences | typing | The source sequence index, tending to infinity. |

Verdict: PASS

Source against note. The note extracts precisely the norm inequality from Proposition 3.5(iii). Its change from Banach to normed spaces is explicitly disclosed and is valid under plan.md section 14. Boundedness is a companion result, not an added premise or a missing part of a note titled only for lower semicontinuity.

Note against Lean. The conclusion is the real lower limit of the full norm sequence, with weak convergence quantified before every test. There is no subsequence assumption, separability assumption, or weak-convergence wrapper that could hide a bound.

Independent proof of the generalization. E′ is Banach even if E is incomplete. Regard J(u_n) as continuous linear functionals on E′, where J(y)(φ)=φ(y). Weak convergence makes this family pointwise bounded; uniform boundedness on E′ and the Hahn–Banach isometry ||J(y)||=||y|| give sup_n||u_n||<∞. Put L=liminf||u_n||. For every unit dual vector φ, convergence of |φ(u_n)| and |φ(u_n)|≤||u_n|| give |φ(x)|≤L. Taking the supremum over the dual unit ball gives ||x||≤L. This proves the normed-space statement independently and serves the project's general functional-analysis limit arguments.

Vacuity and junk values. Constant sequences u_n=x (for example x=1 in ℝ) satisfy the premises. The norm sequence is nonnegative and bounded above by the preceding argument, so its real `liminf` does not use a conditional-completeness fallback. The filter `atTop` on ℕ is nontrivial. No derivative, integral, or division occurs in the statement.

Dependencies of the conclusion. There is no existential constant or witness. The coefficient is exactly 1, independent of E and the sequence. The proof's uniform bound may depend on u but is not substituted for the claimed lower limit.

Readability, strength, and traps. This is the full sequential lower-semicontinuity inequality, expressed in standard duality language. It does not conflate weak and norm convergence, assert norm convergence from weak convergence, or make an L∞-duality claim. Support and vector-valued Lp traps do not arise.

Definitions and closure. `StrongDual ℝ E` is the continuous real linear dual with the operator-norm topology, not the weak-* topology. Weak convergence is expressed explicitly by testing every functional; weak-* convergence explicitly tests every vector. These have the bodies, carriers, and universal quantifiers in Brezis. They do not depend on representatives or arbitrary witnesses. The exported statement closure contains the target theorem only: no project-defined bundle, additional field, or argument-free proposition is hidden in it. These are theorems, not definition notes, so separate definition verdicts are not applicable.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. The global command exited 1 because the built book edition is out of date, and also printed three unrelated paper-task warnings and an aggregate notice of 388 undocumented upstream declarations; that is not a passing global coherence result. The production and challenge exported statement expressions are identical, and the actual source signatures and note's displayed signature agree. This audit does not claim a new Lean build or kernel replay.

