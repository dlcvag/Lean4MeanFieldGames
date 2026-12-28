# WeakStar-Limit-Bounded — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), 3.13(iii), p. 63; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: E is an arbitrary real Banach space (section 3.2, printed p. 57; real scalars are used throughout). E′ is the continuous real linear dual with its operator norm. Weak convergence means convergence against every member of E′, and weak-* convergence means convergence at every x in E (pp. 57–58, 62–63). For every sequence φ_n in E′ and every φ in E′, assume φ_n(x)→φ(x) for every x in E. Then there exists a finite uniform norm bound on all φ_n. The bound may depend on the sequence; no a priori bound is assumed.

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

Source against note and Lean. This is the boundedness conclusion of Proposition 3.13(iii), in its Banach-space setting. `hweak` uses every vector in E, not every bidual vector; `IsBounded (range f)` uses the norm bornology on StrongDual, so it is norm boundedness, not merely pointwise boundedness. Source, prose, challenge and implementation agree.

Independent proof. For every x, the real sequence f_n(x) converges and is bounded. The uniform boundedness principle on Banach E gives a finite C with ||f_n||≤C for all n. Completeness is a genuine standing assumption and is retained.

Witness dependencies. The bound implicit in `IsBounded` may depend on E and the whole sequence f. It is a single bound uniform in n and in all unit vectors, not a separate bound C(x). The source makes no claim that it depends only on the limit f₀.

Vacuity and traps. Constant nonzero functionals on ℝ satisfy the hypotheses. Completeness cannot be silently removed: on c₀₀ with the sup norm, f_n(x)=(n+1)x_n converges to zero for every finitely supported x, whereas ||f_n||=n+1. This excluded example explains the Banach premise. There are no integrals, derivatives, reciprocals or conditional-order limits in the target. The definitions are standard, the conclusion has the full norm strength, and no L∞-duality or L¹-compactness claim is involved.

Definitions and closure. `StrongDual ℝ E` is the continuous real linear dual with the operator-norm topology, not the weak-* topology. Weak convergence is expressed explicitly by testing every functional; weak-* convergence explicitly tests every vector. These have the bodies, carriers, and universal quantifiers in Brezis. They do not depend on representatives or arbitrary witnesses. The exported statement closure contains the target theorem only: no project-defined bundle, additional field, or argument-free proposition is hidden in it. These are theorems, not definition notes, so separate definition verdicts are not applicable.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. The global command exited 1 because the built book edition is out of date, and also printed three unrelated paper-task warnings and an aggregate notice of 388 undocumented upstream declarations; that is not a passing global coherence result. The production and challenge exported statement expressions are identical, and the actual source signatures and note's displayed signature agree. This audit does not claim a new Lean build or kernel replay.

