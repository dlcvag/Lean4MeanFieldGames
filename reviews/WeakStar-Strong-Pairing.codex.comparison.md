# WeakStar-Strong-Pairing — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), 3.13(iv), p. 63; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: E is an arbitrary real Banach space (section 3.2, printed p. 57; real scalars are used throughout). E′ is the continuous real linear dual with its operator norm. Weak convergence means convergence against every member of E′, and weak-* convergence means convergence at every x in E (pp. 57–58, 62–63). For every φ_n in E′, φ in E′, u_n in E and x in E, assume φ_n(y)→φ(y) for every y in E and ||u_n−x||→0. Then φ_n(u_n)→φ(x). The pairing is not asserted for two merely weakly convergent sequences.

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
| `u : ℕ → E` | source | Arbitrary vector sequence. |
| `x : E` | source | Its specified norm limit; distinct from the dummy vector in hweak. |
| `hu : Tendsto u atTop (𝓝 x)` | source | Strong convergence in the original norm topology of E. |

Verdict: PASS

Source against note and Lean. Proposition 3.13(iv) has exactly these data and assumptions: weak-* convergence of functionals on Banach E, and norm convergence of vectors. The scalar evaluation limit is f₀(x). `hu` is in E's norm topology, whereas `hweak` explicitly tests all vectors. The challenge and implementation have the same binders and conclusion.

Independent proof. Uniform boundedness on E gives M=sup_n||f_n||<∞. Decompose

f_n(u_n)−f₀(x)=f_n(u_n−x)+(f_n(x)−f₀(x)).

The first term has absolute value at most M||u_n−x||→0; the second tends to zero by weak-* convergence at the fixed x. No extra bound or uniform-in-x convergence assumption is needed.

Dependencies, vacuity, and junk. The conclusion introduces no constants or witnesses. The internal bound M may depend on the functional sequence. Constant identity functionals and vectors 1 in ℝ satisfy every premise with a nonzero pairing. There are no derivatives, integrals or reciprocals to take junk values.

Readability, strength, and traps. This is the full diagonal pairing theorem. If both sequences were merely weakly convergent, the ℓ² unit vectors and their evaluation functionals would give pairing 1 despite both limits being zero; the formal norm-convergence premise blocks exactly that error. Completeness is present where uniform boundedness requires it. No L∞-dual or L¹-compactness claim occurs.

Definitions and closure. `StrongDual ℝ E` is the continuous real linear dual with the operator-norm topology, not the weak-* topology. Weak convergence is expressed explicitly by testing every functional; weak-* convergence explicitly tests every vector. These have the bodies, carriers, and universal quantifiers in Brezis. They do not depend on representatives or arbitrary witnesses. The exported statement closure contains the target theorem only: no project-defined bundle, additional field, or argument-free proposition is hidden in it. These are theorems, not definition notes, so separate definition verdicts are not applicable.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. The global command exited 1 because the built book edition is out of date, and also printed three unrelated paper-task warnings and an aggregate notice of 388 undocumented upstream declarations; that is not a passing global coherence result. The production and challenge exported statement expressions are identical, and the actual source signatures and note's displayed signature agree. This audit does not claim a new Lean build or kernel replay.

